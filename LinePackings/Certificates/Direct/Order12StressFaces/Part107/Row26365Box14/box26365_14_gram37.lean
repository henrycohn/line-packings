module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.Bounds

/-! # Gram checks for row 26365 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram25_right.bind (run row26365Orientation.signs 1 0x6340))).map Grid.toRows)
private def box26365_14_gram37_run0 : Option (Grid 12) := box26365_14_gram37_run0Rows.map Grid.ofRows
private theorem box26365_14_gram37_run0_eq : (box26365_14_gram25_right.bind (run row26365Orientation.signs 1 0x6340)) = box26365_14_gram37_run0 := by decide +kernel

private theorem box26365_14_gram37_run : box26365_14_gram25_right.bind (run row26365Orientation.signs 1 0x6340) = box26365_14_gram37_run0 :=
  box26365_14_gram37_run0_eq

private def box26365_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram37_run0 0 0 2 9 (-175476098089295) false).map Grid.toRows)
private def box26365_14_gram37_left : Option (Grid 12) := box26365_14_gram37_leftRows.map Grid.ofRows
private theorem box26365_14_gram37_left_eq : splitChild? row26365Orientation.signs box26365_14_gram37_run0 0 0 2 9 (-175476098089295) false = box26365_14_gram37_left := by decide +kernel

private def box26365_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram37_run0 0 0 2 9 (-175476098089295) true).map Grid.toRows)
private def box26365_14_gram37_right : Option (Grid 12) := box26365_14_gram37_rightRows.map Grid.ofRows
private theorem box26365_14_gram37_right_eq : splitChild? row26365Orientation.signs box26365_14_gram37_run0 0 0 2 9 (-175476098089295) true = box26365_14_gram37_right := by decide +kernel

private def box26365_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram37_left.bind (run row26365Orientation.signs 10 0xa186907263527042a821a297a16552937492a742))).map Grid.toRows)
private def box26365_14_gram38_run0 : Option (Grid 12) := box26365_14_gram38_run0Rows.map Grid.ofRows
private theorem box26365_14_gram38_run0_eq : (box26365_14_gram37_left.bind (run row26365Orientation.signs 10 0xa186907263527042a821a297a16552937492a742)) = box26365_14_gram38_run0 := by decide +kernel

private theorem box26365_14_gram38_run : box26365_14_gram37_left.bind (run row26365Orientation.signs 10 0xa186907263527042a821a297a16552937492a742) = box26365_14_gram38_run0 :=
  box26365_14_gram38_run0_eq

private def box26365_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram38_run0 0 0 2 4 (-114139855271246) false).map Grid.toRows)
private def box26365_14_gram38_left : Option (Grid 12) := box26365_14_gram38_leftRows.map Grid.ofRows
private theorem box26365_14_gram38_left_eq : splitChild? row26365Orientation.signs box26365_14_gram38_run0 0 0 2 4 (-114139855271246) false = box26365_14_gram38_left := by decide +kernel

private def box26365_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram38_run0 0 0 2 4 (-114139855271246) true).map Grid.toRows)
private def box26365_14_gram38_right : Option (Grid 12) := box26365_14_gram38_rightRows.map Grid.ofRows
private theorem box26365_14_gram38_right_eq : splitChild? row26365Orientation.signs box26365_14_gram38_run0 0 0 2 4 (-114139855271246) true = box26365_14_gram38_right := by decide +kernel

private def box26365_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram38_left.bind (run row26365Orientation.signs 3 0x904232402140))).map Grid.toRows)
private def box26365_14_gram39_run0 : Option (Grid 12) := box26365_14_gram39_run0Rows.map Grid.ofRows
private theorem box26365_14_gram39_run0_eq : (box26365_14_gram38_left.bind (run row26365Orientation.signs 3 0x904232402140)) = box26365_14_gram39_run0 := by decide +kernel

private theorem box26365_14_gram39_run : box26365_14_gram38_left.bind (run row26365Orientation.signs 3 0x904232402140) = box26365_14_gram39_run0 :=
  box26365_14_gram39_run0_eq

private def box26365_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram39_run0 0 0 2 9 (-181118318698164) false).map Grid.toRows)
private def box26365_14_gram39_left : Option (Grid 12) := box26365_14_gram39_leftRows.map Grid.ofRows
private theorem box26365_14_gram39_left_eq : splitChild? row26365Orientation.signs box26365_14_gram39_run0 0 0 2 9 (-181118318698164) false = box26365_14_gram39_left := by decide +kernel

private def box26365_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram39_run0 0 0 2 9 (-181118318698164) true).map Grid.toRows)
private def box26365_14_gram39_right : Option (Grid 12) := box26365_14_gram39_rightRows.map Grid.ofRows
private theorem box26365_14_gram39_right_eq : splitChild? row26365Orientation.signs box26365_14_gram39_run0 0 0 2 9 (-181118318698164) true = box26365_14_gram39_right := by decide +kernel

private def box26365_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram39_left.bind (run row26365Orientation.signs 32 0xb6a8b287a16587b265a1a861b287a16587b265a1b28787b2a297b28782a6a16587b2a74265a1a861a16565a18761a2618261a821a297b2877196a186a165619487b29162a74265a18761a2618521b2877196a186a1656194916265a18761a8219140a18671946194907271427042a8219140a276a165916587646593529376927492916296429042))).map Grid.toRows)
private def box26365_14_gram40_run0 : Option (Grid 12) := box26365_14_gram40_run0Rows.map Grid.ofRows
private theorem box26365_14_gram40_run0_eq : (box26365_14_gram39_left.bind (run row26365Orientation.signs 32 0xb6a8b287a16587b265a1a861b287a16587b265a1b28787b2a297b28782a6a16587b2a74265a1a861a16565a18761a2618261a821a297b2877196a186a165619487b29162a74265a18761a2618521b2877196a186a1656194916265a18761a8219140a18671946194907271427042a8219140a276a165916587646593529376927492916296429042)) = box26365_14_gram40_run0 := by decide +kernel

private def box26365_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram40_run0.bind (run row26365Orientation.signs 32 0xb6a8b287a16587b265a1a861b287a16587b265a1b28787b2a297b28782a6a16587b2a74265a1a861a16565a18761a2618261a821a297b2877196a186a165619487b29162a74265a1))).map Grid.toRows)
private def box26365_14_gram40_run32 : Option (Grid 12) := box26365_14_gram40_run32Rows.map Grid.ofRows
private theorem box26365_14_gram40_run32_eq : (box26365_14_gram40_run0.bind (run row26365Orientation.signs 32 0xb6a8b287a16587b265a1a861b287a16587b265a1b28787b2a297b28782a6a16587b2a74265a1a861a16565a18761a2618261a821a297b2877196a186a165619487b29162a74265a1)) = box26365_14_gram40_run32 := by decide +kernel

private def box26365_14_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram40_run32.bind (run row26365Orientation.signs 4 0xb6a8b287a16587b2))).map Grid.toRows)
private def box26365_14_gram40_run64 : Option (Grid 12) := box26365_14_gram40_run64Rows.map Grid.ofRows
private theorem box26365_14_gram40_run64_eq : (box26365_14_gram40_run32.bind (run row26365Orientation.signs 4 0xb6a8b287a16587b2)) = box26365_14_gram40_run64 := by decide +kernel

private theorem box26365_14_gram40_run : box26365_14_gram39_left.bind (run row26365Orientation.signs 68 0xb6a8b287a16587b265a1a861b287a16587b265a1b28787b2a297b28782a6a16587b2a74265a1a861a16565a18761a2618261a821a297b2877196a186a165619487b29162a74265a18761a2618521b2877196a186a1656194916265a18761a8219140a18671946194907271427042a8219140a276a165916587646593529376927492916296429042) = box26365_14_gram40_run64 :=
  run_from_eq row26365Orientation.signs 32 36 0xb6a8b287a16587b265a1a861b287a16587b265a1b28787b2a297b28782a6a16587b2a74265a1a861a16565a18761a2618261a821a297b2877196a186a165619487b29162a74265a18761a2618521b2877196a186a1656194916265a18761a8219140a18671946194907271427042a8219140a276a165916587646593529376927492916296429042 box26365_14_gram40_run0_eq (run_from_eq row26365Orientation.signs 32 4 0xb6a8b287a16587b265a1a861b287a16587b265a1b28787b2a297b28782a6a16587b2a74265a1a861a16565a18761a2618261a821a297b2877196a186a165619487b29162a74265a1 box26365_14_gram40_run32_eq (box26365_14_gram40_run64_eq))

private def box26365_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram40_run64 0 0 2 4 (-117888479404515) false).map Grid.toRows)
private def box26365_14_gram40_left : Option (Grid 12) := box26365_14_gram40_leftRows.map Grid.ofRows
private theorem box26365_14_gram40_left_eq : splitChild? row26365Orientation.signs box26365_14_gram40_run64 0 0 2 4 (-117888479404515) false = box26365_14_gram40_left := by decide +kernel

private def box26365_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram40_run64 0 0 2 4 (-117888479404515) true).map Grid.toRows)
private def box26365_14_gram40_right : Option (Grid 12) := box26365_14_gram40_rightRows.map Grid.ofRows
private theorem box26365_14_gram40_right_eq : splitChild? row26365Orientation.signs box26365_14_gram40_run64 0 0 2 4 (-117888479404515) true = box26365_14_gram40_right := by decide +kernel

private def box26365_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram40_left.bind (run row26365Orientation.signs 32 0x71b881b771b6b1a5a165b582813265a1b681b561856182b7b1a5a165b182b53265a18761714082b7b28785a6b1a6a186619487b27642714270428761826191407140719661945293749291629642764271429042704232402140))).map Grid.toRows)
private def box26365_14_gram41_run0 : Option (Grid 12) := box26365_14_gram41_run0Rows.map Grid.ofRows
private theorem box26365_14_gram41_run0_eq : (box26365_14_gram40_left.bind (run row26365Orientation.signs 32 0x71b881b771b6b1a5a165b582813265a1b681b561856182b7b1a5a165b182b53265a18761714082b7b28785a6b1a6a186619487b27642714270428761826191407140719661945293749291629642764271429042704232402140)) = box26365_14_gram41_run0 := by decide +kernel

private def box26365_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram41_run0.bind (run row26365Orientation.signs 13 0x71b881b771b6b1a5a165b582813265a1b681b561856182b7b1a5))).map Grid.toRows)
private def box26365_14_gram41_run32 : Option (Grid 12) := box26365_14_gram41_run32Rows.map Grid.ofRows
private theorem box26365_14_gram41_run32_eq : (box26365_14_gram41_run0.bind (run row26365Orientation.signs 13 0x71b881b771b6b1a5a165b582813265a1b681b561856182b7b1a5)) = box26365_14_gram41_run32 := by decide +kernel

private theorem box26365_14_gram41_run : box26365_14_gram40_left.bind (run row26365Orientation.signs 45 0x71b881b771b6b1a5a165b582813265a1b681b561856182b7b1a5a165b182b53265a18761714082b7b28785a6b1a6a186619487b27642714270428761826191407140719661945293749291629642764271429042704232402140) = box26365_14_gram41_run32 :=
  run_from_eq row26365Orientation.signs 32 13 0x71b881b771b6b1a5a165b582813265a1b681b561856182b7b1a5a165b182b53265a18761714082b7b28785a6b1a6a186619487b27642714270428761826191407140719661945293749291629642764271429042704232402140 box26365_14_gram41_run0_eq (box26365_14_gram41_run32_eq)

def box26365_14_gram41 : Tree 12 := .close 45 0x71b881b771b6b1a5a165b582813265a1b681b561856182b7b1a5a165b182b53265a18761714082b7b28785a6b1a6a186619487b27642714270428761826191407140719661945293749291629642764271429042704232402140
private theorem box26365_14_gram41_checked : box26365_14_gram41.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram41_run (by decide +kernel)

private def box26365_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram40_right.bind (run row26365Orientation.signs 32 0xb082b0728032b281b27132407140214082b7b18781a6b1a5a1656194b18271427042b53265a1b27187615361826152618721329021609340634091407140b1a6a186b1a5639461946094b5a276927492916296427642714290427042604265a1))).map Grid.toRows)
private def box26365_14_gram42_run0 : Option (Grid 12) := box26365_14_gram42_run0Rows.map Grid.ofRows
private theorem box26365_14_gram42_run0_eq : (box26365_14_gram40_right.bind (run row26365Orientation.signs 32 0xb082b0728032b281b27132407140214082b7b18781a6b1a5a1656194b18271427042b53265a1b27187615361826152618721329021609340634091407140b1a6a186b1a5639461946094b5a276927492916296427642714290427042604265a1)) = box26365_14_gram42_run0 := by decide +kernel

private def box26365_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram42_run0.bind (run row26365Orientation.signs 16 0xb082b0728032b281b27132407140214082b7b18781a6b1a5a1656194b1827142))).map Grid.toRows)
private def box26365_14_gram42_run32 : Option (Grid 12) := box26365_14_gram42_run32Rows.map Grid.ofRows
private theorem box26365_14_gram42_run32_eq : (box26365_14_gram42_run0.bind (run row26365Orientation.signs 16 0xb082b0728032b281b27132407140214082b7b18781a6b1a5a1656194b1827142)) = box26365_14_gram42_run32 := by decide +kernel

private theorem box26365_14_gram42_run : box26365_14_gram40_right.bind (run row26365Orientation.signs 48 0xb082b0728032b281b27132407140214082b7b18781a6b1a5a1656194b18271427042b53265a1b27187615361826152618721329021609340634091407140b1a6a186b1a5639461946094b5a276927492916296427642714290427042604265a1) = box26365_14_gram42_run32 :=
  run_from_eq row26365Orientation.signs 32 16 0xb082b0728032b281b27132407140214082b7b18781a6b1a5a1656194b18271427042b53265a1b27187615361826152618721329021609340634091407140b1a6a186b1a5639461946094b5a276927492916296427642714290427042604265a1 box26365_14_gram42_run0_eq (box26365_14_gram42_run32_eq)

def box26365_14_gram42 : Tree 12 := .close 48 0xb082b0728032b281b27132407140214082b7b18781a6b1a5a1656194b18271427042b53265a1b27187615361826152618721329021609340634091407140b1a6a186b1a5639461946094b5a276927492916296427642714290427042604265a1
private theorem box26365_14_gram42_checked : box26365_14_gram42.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram42_run (by decide +kernel)

def box26365_14_gram40 : Tree 12 := .split 68 0xb6a8b287a16587b265a1a861b287a16587b265a1b28787b2a297b28782a6a16587b2a74265a1a861a16565a18761a2618261a821a297b2877196a186a165619487b29162a74265a18761a2618521b2877196a186a1656194916265a18761a8219140a18671946194907271427042a8219140a276a165916587646593529376927492916296429042 2 4 (-117888479404515) box26365_14_gram41 box26365_14_gram42
private theorem box26365_14_gram40_checked : box26365_14_gram40.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram40_run box26365_14_gram40_left_eq box26365_14_gram40_right_eq box26365_14_gram41_checked box26365_14_gram42_checked

private def box26365_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram39_right.bind (run row26365Orientation.signs 20 0xa16565a187617196a18661947142a821852191409130a276a1656593529376927492907291629642))).map Grid.toRows)
private def box26365_14_gram43_run0 : Option (Grid 12) := box26365_14_gram43_run0Rows.map Grid.ofRows
private theorem box26365_14_gram43_run0_eq : (box26365_14_gram39_right.bind (run row26365Orientation.signs 20 0xa16565a187617196a18661947142a821852191409130a276a1656593529376927492907291629642)) = box26365_14_gram43_run0 := by decide +kernel

private theorem box26365_14_gram43_run : box26365_14_gram39_right.bind (run row26365Orientation.signs 20 0xa16565a187617196a18661947142a821852191409130a276a1656593529376927492907291629642) = box26365_14_gram43_run0 :=
  box26365_14_gram43_run0_eq

private def box26365_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram43_run0 0 0 2 4 (-117888479404515) false).map Grid.toRows)
private def box26365_14_gram43_left : Option (Grid 12) := box26365_14_gram43_leftRows.map Grid.ofRows
private theorem box26365_14_gram43_left_eq : splitChild? row26365Orientation.signs box26365_14_gram43_run0 0 0 2 4 (-117888479404515) false = box26365_14_gram43_left := by decide +kernel

private def box26365_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram43_run0 0 0 2 4 (-117888479404515) true).map Grid.toRows)
private def box26365_14_gram43_right : Option (Grid 12) := box26365_14_gram43_rightRows.map Grid.ofRows
private theorem box26365_14_gram43_right_eq : splitChild? row26365Orientation.signs box26365_14_gram43_run0 0 0 2 4 (-117888479404515) true = box26365_14_gram43_right := by decide +kernel

private def box26365_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram43_left.bind (run row26365Orientation.signs 32 0x7140741071b881b771b6b1a5a16587b2b582b182b53265a1b681856182b7b28785a6b1a6a186b1a5a165619487b2b3829162b53265a1876153217140b6a882b7b287a16561948764529376427142704265a1a8618761a821532191407140a2977196a186a1656194529374929162a74296427642714290427042843265a1a2618261a82132402140))).map Grid.toRows)
private def box26365_14_gram44_run0 : Option (Grid 12) := box26365_14_gram44_run0Rows.map Grid.ofRows
private theorem box26365_14_gram44_run0_eq : (box26365_14_gram43_left.bind (run row26365Orientation.signs 32 0x7140741071b881b771b6b1a5a16587b2b582b182b53265a1b681856182b7b28785a6b1a6a186b1a5a165619487b2b3829162b53265a1876153217140b6a882b7b287a16561948764529376427142704265a1a8618761a821532191407140a2977196a186a1656194529374929162a74296427642714290427042843265a1a2618261a82132402140)) = box26365_14_gram44_run0 := by decide +kernel

private def box26365_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram44_run0.bind (run row26365Orientation.signs 32 0x7140741071b881b771b6b1a5a16587b2b582b182b53265a1b681856182b7b28785a6b1a6a186b1a5a165619487b2b3829162b53265a1876153217140b6a882b7b287a16561948764))).map Grid.toRows)
private def box26365_14_gram44_run32 : Option (Grid 12) := box26365_14_gram44_run32Rows.map Grid.ofRows
private theorem box26365_14_gram44_run32_eq : (box26365_14_gram44_run0.bind (run row26365Orientation.signs 32 0x7140741071b881b771b6b1a5a16587b2b582b182b53265a1b681856182b7b28785a6b1a6a186b1a5a165619487b2b3829162b53265a1876153217140b6a882b7b287a16561948764)) = box26365_14_gram44_run32 := by decide +kernel

private def box26365_14_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram44_run32.bind (run row26365Orientation.signs 4 0x7140741071b881b7))).map Grid.toRows)
private def box26365_14_gram44_run64 : Option (Grid 12) := box26365_14_gram44_run64Rows.map Grid.ofRows
private theorem box26365_14_gram44_run64_eq : (box26365_14_gram44_run32.bind (run row26365Orientation.signs 4 0x7140741071b881b7)) = box26365_14_gram44_run64 := by decide +kernel

private theorem box26365_14_gram44_run : box26365_14_gram43_left.bind (run row26365Orientation.signs 68 0x7140741071b881b771b6b1a5a16587b2b582b182b53265a1b681856182b7b28785a6b1a6a186b1a5a165619487b2b3829162b53265a1876153217140b6a882b7b287a16561948764529376427142704265a1a8618761a821532191407140a2977196a186a1656194529374929162a74296427642714290427042843265a1a2618261a82132402140) = box26365_14_gram44_run64 :=
  run_from_eq row26365Orientation.signs 32 36 0x7140741071b881b771b6b1a5a16587b2b582b182b53265a1b681856182b7b28785a6b1a6a186b1a5a165619487b2b3829162b53265a1876153217140b6a882b7b287a16561948764529376427142704265a1a8618761a821532191407140a2977196a186a1656194529374929162a74296427642714290427042843265a1a2618261a82132402140 box26365_14_gram44_run0_eq (run_from_eq row26365Orientation.signs 32 4 0x7140741071b881b771b6b1a5a16587b2b582b182b53265a1b681856182b7b28785a6b1a6a186b1a5a165619487b2b3829162b53265a1876153217140b6a882b7b287a16561948764 box26365_14_gram44_run32_eq (box26365_14_gram44_run64_eq))

def box26365_14_gram44 : Tree 12 := .close 68 0x7140741071b881b771b6b1a5a16587b2b582b182b53265a1b681856182b7b28785a6b1a6a186b1a5a165619487b2b3829162b53265a1876153217140b6a882b7b287a16561948764529376427142704265a1a8618761a821532191407140a2977196a186a1656194529374929162a74296427642714290427042843265a1a2618261a82132402140
private theorem box26365_14_gram44_checked : box26365_14_gram44.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram44_run (by decide +kernel)

private def box26365_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram43_right.bind (run row26365Orientation.signs 32 0x52b35283b25385b2b582b382b352b53252a1b271a261852153213240214082b7b1a6a186b1a5a16561945293b692b9727142b53265a18761a8215321329021609340914071406140b28760947692749296427142904270426042))).map Grid.toRows)
private def box26365_14_gram45_run0 : Option (Grid 12) := box26365_14_gram45_run0Rows.map Grid.ofRows
private theorem box26365_14_gram45_run0_eq : (box26365_14_gram43_right.bind (run row26365Orientation.signs 32 0x52b35283b25385b2b582b382b352b53252a1b271a261852153213240214082b7b1a6a186b1a5a16561945293b692b9727142b53265a18761a8215321329021609340914071406140b28760947692749296427142904270426042)) = box26365_14_gram45_run0 := by decide +kernel

private def box26365_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram45_run0.bind (run row26365Orientation.signs 13 0x52b35283b25385b2b582b382b352b53252a1b271a26185215321))).map Grid.toRows)
private def box26365_14_gram45_run32 : Option (Grid 12) := box26365_14_gram45_run32Rows.map Grid.ofRows
private theorem box26365_14_gram45_run32_eq : (box26365_14_gram45_run0.bind (run row26365Orientation.signs 13 0x52b35283b25385b2b582b382b352b53252a1b271a26185215321)) = box26365_14_gram45_run32 := by decide +kernel

private theorem box26365_14_gram45_run : box26365_14_gram43_right.bind (run row26365Orientation.signs 45 0x52b35283b25385b2b582b382b352b53252a1b271a261852153213240214082b7b1a6a186b1a5a16561945293b692b9727142b53265a18761a8215321329021609340914071406140b28760947692749296427142904270426042) = box26365_14_gram45_run32 :=
  run_from_eq row26365Orientation.signs 32 13 0x52b35283b25385b2b582b382b352b53252a1b271a261852153213240214082b7b1a6a186b1a5a16561945293b692b9727142b53265a18761a8215321329021609340914071406140b28760947692749296427142904270426042 box26365_14_gram45_run0_eq (box26365_14_gram45_run32_eq)

def box26365_14_gram45 : Tree 12 := .close 45 0x52b35283b25385b2b582b382b352b53252a1b271a261852153213240214082b7b1a6a186b1a5a16561945293b692b9727142b53265a18761a8215321329021609340914071406140b28760947692749296427142904270426042
private theorem box26365_14_gram45_checked : box26365_14_gram45.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram45_run (by decide +kernel)

def box26365_14_gram43 : Tree 12 := .split 20 0xa16565a187617196a18661947142a821852191409130a276a1656593529376927492907291629642 2 4 (-117888479404515) box26365_14_gram44 box26365_14_gram45
private theorem box26365_14_gram43_checked : box26365_14_gram43.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram43_run box26365_14_gram43_left_eq box26365_14_gram43_right_eq box26365_14_gram44_checked box26365_14_gram45_checked

def box26365_14_gram39 : Tree 12 := .split 3 0x904232402140 2 9 (-181118318698164) box26365_14_gram40 box26365_14_gram43
private theorem box26365_14_gram39_checked : box26365_14_gram39.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram39_run box26365_14_gram39_left_eq box26365_14_gram39_right_eq box26365_14_gram40_checked box26365_14_gram43_checked

private def box26365_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram38_right.bind (run row26365Orientation.signs 32 0xb084b074b482b472b0728432b2818261b4803240b297b1a5a1656194b4838143b382b082b9729142b53265a152a1a26182615261806132415321b980986084602140b287a186a165b0a46194219498648764a06465935293b4838043b072764270426042a8218460934063409140a297a165916563946094a26465937492a74296429042a261))).map Grid.toRows)
private def box26365_14_gram46_run0 : Option (Grid 12) := box26365_14_gram46_run0Rows.map Grid.ofRows
private theorem box26365_14_gram46_run0_eq : (box26365_14_gram38_right.bind (run row26365Orientation.signs 32 0xb084b074b482b472b0728432b2818261b4803240b297b1a5a1656194b4838143b382b082b9729142b53265a152a1a26182615261806132415321b980986084602140b287a186a165b0a46194219498648764a06465935293b4838043b072764270426042a8218460934063409140a297a165916563946094a26465937492a74296429042a261)) = box26365_14_gram46_run0 := by decide +kernel

private def box26365_14_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram46_run0.bind (run row26365Orientation.signs 32 0xb084b074b482b472b0728432b2818261b4803240b297b1a5a1656194b4838143b382b082b9729142b53265a152a1a26182615261806132415321b980986084602140b287a186))).map Grid.toRows)
private def box26365_14_gram46_run32 : Option (Grid 12) := box26365_14_gram46_run32Rows.map Grid.ofRows
private theorem box26365_14_gram46_run32_eq : (box26365_14_gram46_run0.bind (run row26365Orientation.signs 32 0xb084b074b482b472b0728432b2818261b4803240b297b1a5a1656194b4838143b382b082b9729142b53265a152a1a26182615261806132415321b980986084602140b287a186)) = box26365_14_gram46_run32 := by decide +kernel

private def box26365_14_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram46_run32.bind (run row26365Orientation.signs 3 0xb084b074b482))).map Grid.toRows)
private def box26365_14_gram46_run64 : Option (Grid 12) := box26365_14_gram46_run64Rows.map Grid.ofRows
private theorem box26365_14_gram46_run64_eq : (box26365_14_gram46_run32.bind (run row26365Orientation.signs 3 0xb084b074b482)) = box26365_14_gram46_run64 := by decide +kernel

private theorem box26365_14_gram46_run : box26365_14_gram38_right.bind (run row26365Orientation.signs 67 0xb084b074b482b472b0728432b2818261b4803240b297b1a5a1656194b4838143b382b082b9729142b53265a152a1a26182615261806132415321b980986084602140b287a186a165b0a46194219498648764a06465935293b4838043b072764270426042a8218460934063409140a297a165916563946094a26465937492a74296429042a261) = box26365_14_gram46_run64 :=
  run_from_eq row26365Orientation.signs 32 35 0xb084b074b482b472b0728432b2818261b4803240b297b1a5a1656194b4838143b382b082b9729142b53265a152a1a26182615261806132415321b980986084602140b287a186a165b0a46194219498648764a06465935293b4838043b072764270426042a8218460934063409140a297a165916563946094a26465937492a74296429042a261 box26365_14_gram46_run0_eq (run_from_eq row26365Orientation.signs 32 3 0xb084b074b482b472b0728432b2818261b4803240b297b1a5a1656194b4838143b382b082b9729142b53265a152a1a26182615261806132415321b980986084602140b287a186 box26365_14_gram46_run32_eq (box26365_14_gram46_run64_eq))

def box26365_14_gram46 : Tree 12 := .close 67 0xb084b074b482b472b0728432b2818261b4803240b297b1a5a1656194b4838143b382b082b9729142b53265a152a1a26182615261806132415321b980986084602140b287a186a165b0a46194219498648764a06465935293b4838043b072764270426042a8218460934063409140a297a165916563946094a26465937492a74296429042a261
private theorem box26365_14_gram46_checked : box26365_14_gram46.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram46_run (by decide +kernel)

def box26365_14_gram38 : Tree 12 := .split 10 0xa186907263527042a821a297a16552937492a742 2 4 (-114139855271246) box26365_14_gram39 box26365_14_gram46
private theorem box26365_14_gram38_checked : box26365_14_gram38.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram38_run box26365_14_gram38_left_eq box26365_14_gram38_right_eq box26365_14_gram39_checked box26365_14_gram46_checked

private def box26365_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram37_right.bind (run row26365Orientation.signs 10 0xa18690727042a821a297a1656394659374929642))).map Grid.toRows)
private def box26365_14_gram47_run0 : Option (Grid 12) := box26365_14_gram47_run0Rows.map Grid.ofRows
private theorem box26365_14_gram47_run0_eq : (box26365_14_gram37_right.bind (run row26365Orientation.signs 10 0xa18690727042a821a297a1656394659374929642)) = box26365_14_gram47_run0 := by decide +kernel

private theorem box26365_14_gram47_run : box26365_14_gram37_right.bind (run row26365Orientation.signs 10 0xa18690727042a821a297a1656394659374929642) = box26365_14_gram47_run0 :=
  box26365_14_gram47_run0_eq

private def box26365_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram47_run0 0 0 2 4 (-114139855271246) false).map Grid.toRows)
private def box26365_14_gram47_left : Option (Grid 12) := box26365_14_gram47_leftRows.map Grid.ofRows
private theorem box26365_14_gram47_left_eq : splitChild? row26365Orientation.signs box26365_14_gram47_run0 0 0 2 4 (-114139855271246) false = box26365_14_gram47_left := by decide +kernel

private def box26365_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram47_run0 0 0 2 4 (-114139855271246) true).map Grid.toRows)
private def box26365_14_gram47_right : Option (Grid 12) := box26365_14_gram47_rightRows.map Grid.ofRows
private theorem box26365_14_gram47_right_eq : splitChild? row26365Orientation.signs box26365_14_gram47_run0 0 0 2 4 (-114139855271246) true = box26365_14_gram47_right := by decide +kernel

private def box26365_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram47_left.bind (run row26365Orientation.signs 1 0x3240))).map Grid.toRows)
private def box26365_14_gram48_run0 : Option (Grid 12) := box26365_14_gram48_run0Rows.map Grid.ofRows
private theorem box26365_14_gram48_run0_eq : (box26365_14_gram47_left.bind (run row26365Orientation.signs 1 0x3240)) = box26365_14_gram48_run0 := by decide +kernel

private theorem box26365_14_gram48_run : box26365_14_gram47_left.bind (run row26365Orientation.signs 1 0x3240) = box26365_14_gram48_run0 :=
  box26365_14_gram48_run0_eq

private def box26365_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram48_run0 0 0 2 9 (-169833877480426) false).map Grid.toRows)
private def box26365_14_gram48_left : Option (Grid 12) := box26365_14_gram48_leftRows.map Grid.ofRows
private theorem box26365_14_gram48_left_eq : splitChild? row26365Orientation.signs box26365_14_gram48_run0 0 0 2 9 (-169833877480426) false = box26365_14_gram48_left := by decide +kernel

private def box26365_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram48_run0 0 0 2 9 (-169833877480426) true).map Grid.toRows)
private def box26365_14_gram48_right : Option (Grid 12) := box26365_14_gram48_rightRows.map Grid.ofRows
private theorem box26365_14_gram48_right_eq : splitChild? row26365Orientation.signs box26365_14_gram48_run0 0 0 2 9 (-169833877480426) true = box26365_14_gram48_right := by decide +kernel

private def box26365_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram48_left.bind (run row26365Orientation.signs 1 0x9072))).map Grid.toRows)
private def box26365_14_gram49_run0 : Option (Grid 12) := box26365_14_gram49_run0Rows.map Grid.ofRows
private theorem box26365_14_gram49_run0_eq : (box26365_14_gram48_left.bind (run row26365Orientation.signs 1 0x9072)) = box26365_14_gram49_run0 := by decide +kernel

private theorem box26365_14_gram49_run : box26365_14_gram48_left.bind (run row26365Orientation.signs 1 0x9072) = box26365_14_gram49_run0 :=
  box26365_14_gram49_run0_eq

private def box26365_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram49_run0 0 0 2 4 (-117888479404515) false).map Grid.toRows)
private def box26365_14_gram49_left : Option (Grid 12) := box26365_14_gram49_leftRows.map Grid.ofRows
private theorem box26365_14_gram49_left_eq : splitChild? row26365Orientation.signs box26365_14_gram49_run0 0 0 2 4 (-117888479404515) false = box26365_14_gram49_left := by decide +kernel

private def box26365_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram49_run0 0 0 2 4 (-117888479404515) true).map Grid.toRows)
private def box26365_14_gram49_right : Option (Grid 12) := box26365_14_gram49_rightRows.map Grid.ofRows
private theorem box26365_14_gram49_right_eq : splitChild? row26365Orientation.signs box26365_14_gram49_run0 0 0 2 4 (-117888479404515) true = box26365_14_gram49_right := by decide +kernel

private def box26365_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram49_left.bind (run row26365Orientation.signs 32 0x76b1b681b1a5a165b582b182b5328532b13265a1b32185ba82b7b287b1a6a186b1a5a165529387b2b692b382b53265a18761a821532182b7a297b287a165619452939162a74265a18761a26153217140a18671946194876452939162764271427042a821914091307492964290428432a26132402140))).map Grid.toRows)
private def box26365_14_gram50_run0 : Option (Grid 12) := box26365_14_gram50_run0Rows.map Grid.ofRows
private theorem box26365_14_gram50_run0_eq : (box26365_14_gram49_left.bind (run row26365Orientation.signs 32 0x76b1b681b1a5a165b582b182b5328532b13265a1b32185ba82b7b287b1a6a186b1a5a165529387b2b692b382b53265a18761a821532182b7a297b287a165619452939162a74265a18761a26153217140a18671946194876452939162764271427042a821914091307492964290428432a26132402140)) = box26365_14_gram50_run0 := by decide +kernel

private def box26365_14_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram50_run0.bind (run row26365Orientation.signs 27 0x76b1b681b1a5a165b582b182b5328532b13265a1b32185ba82b7b287b1a6a186b1a5a165529387b2b692b382b53265a18761a8215321))).map Grid.toRows)
private def box26365_14_gram50_run32 : Option (Grid 12) := box26365_14_gram50_run32Rows.map Grid.ofRows
private theorem box26365_14_gram50_run32_eq : (box26365_14_gram50_run0.bind (run row26365Orientation.signs 27 0x76b1b681b1a5a165b582b182b5328532b13265a1b32185ba82b7b287b1a6a186b1a5a165529387b2b692b382b53265a18761a8215321)) = box26365_14_gram50_run32 := by decide +kernel

private theorem box26365_14_gram50_run : box26365_14_gram49_left.bind (run row26365Orientation.signs 59 0x76b1b681b1a5a165b582b182b5328532b13265a1b32185ba82b7b287b1a6a186b1a5a165529387b2b692b382b53265a18761a821532182b7a297b287a165619452939162a74265a18761a26153217140a18671946194876452939162764271427042a821914091307492964290428432a26132402140) = box26365_14_gram50_run32 :=
  run_from_eq row26365Orientation.signs 32 27 0x76b1b681b1a5a165b582b182b5328532b13265a1b32185ba82b7b287b1a6a186b1a5a165529387b2b692b382b53265a18761a821532182b7a297b287a165619452939162a74265a18761a26153217140a18671946194876452939162764271427042a821914091307492964290428432a26132402140 box26365_14_gram50_run0_eq (box26365_14_gram50_run32_eq)

def box26365_14_gram50 : Tree 12 := .close 59 0x76b1b681b1a5a165b582b182b5328532b13265a1b32185ba82b7b287b1a6a186b1a5a165529387b2b692b382b53265a18761a821532182b7a297b287a165619452939162a74265a18761a26153217140a18671946194876452939162764271427042a821914091307492964290428432a26132402140
private theorem box26365_14_gram50_checked : box26365_14_gram50.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram49_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram50_run (by decide +kernel)

private def box26365_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram49_right.bind (run row26365Orientation.signs 22 0xa195a962a261a951a2512140a186a165619465935293a8212160934063409140614091306094964290426042))).map Grid.toRows)
private def box26365_14_gram51_run0 : Option (Grid 12) := box26365_14_gram51_run0Rows.map Grid.ofRows
private theorem box26365_14_gram51_run0_eq : (box26365_14_gram49_right.bind (run row26365Orientation.signs 22 0xa195a962a261a951a2512140a186a165619465935293a8212160934063409140614091306094964290426042)) = box26365_14_gram51_run0 := by decide +kernel

private theorem box26365_14_gram51_run : box26365_14_gram49_right.bind (run row26365Orientation.signs 22 0xa195a962a261a951a2512140a186a165619465935293a8212160934063409140614091306094964290426042) = box26365_14_gram51_run0 :=
  box26365_14_gram51_run0_eq

def box26365_14_gram51 : Tree 12 := .close 22 0xa195a962a261a951a2512140a186a165619465935293a8212160934063409140614091306094964290426042
private theorem box26365_14_gram51_checked : box26365_14_gram51.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram49_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram51_run (by decide +kernel)

def box26365_14_gram49 : Tree 12 := .split 1 0x9072 2 4 (-117888479404515) box26365_14_gram50 box26365_14_gram51
private theorem box26365_14_gram49_checked : box26365_14_gram49.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram48_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram49_run box26365_14_gram49_left_eq box26365_14_gram49_right_eq box26365_14_gram50_checked box26365_14_gram51_checked

private def box26365_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram48_right.bind (run row26365Orientation.signs 1 0x9072))).map Grid.toRows)
private def box26365_14_gram52_run0 : Option (Grid 12) := box26365_14_gram52_run0Rows.map Grid.ofRows
private theorem box26365_14_gram52_run0_eq : (box26365_14_gram48_right.bind (run row26365Orientation.signs 1 0x9072)) = box26365_14_gram52_run0 := by decide +kernel

private theorem box26365_14_gram52_run : box26365_14_gram48_right.bind (run row26365Orientation.signs 1 0x9072) = box26365_14_gram52_run0 :=
  box26365_14_gram52_run0_eq

private def box26365_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram52_run0 0 0 2 4 (-117888479404515) false).map Grid.toRows)
private def box26365_14_gram52_left : Option (Grid 12) := box26365_14_gram52_leftRows.map Grid.ofRows
private theorem box26365_14_gram52_left_eq : splitChild? row26365Orientation.signs box26365_14_gram52_run0 0 0 2 4 (-117888479404515) false = box26365_14_gram52_left := by decide +kernel

private def box26365_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram52_run0 0 0 2 4 (-117888479404515) true).map Grid.toRows)
private def box26365_14_gram52_right : Option (Grid 12) := box26365_14_gram52_rightRows.map Grid.ofRows
private theorem box26365_14_gram52_right_eq : splitChild? row26365Orientation.signs box26365_14_gram52_run0 0 0 2 4 (-117888479404515) true = box26365_14_gram52_right := by decide +kernel

private def box26365_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram52_left.bind (run row26365Orientation.signs 32 0xb486b476b674b483b382b472b372b6a1b681b281b287b1a6b1a5a16587b2b692b972b932b53265a1b321532182b7b287b1a6b1a5a165529387b2b692b382b972b53265a18761532182b7b287a186a16561945293916265a18761a82153217140a186a1657194619487647364659352939162764271427042532191409130529374926392964290428432a82132402140))).map Grid.toRows)
private def box26365_14_gram53_run0 : Option (Grid 12) := box26365_14_gram53_run0Rows.map Grid.ofRows
private theorem box26365_14_gram53_run0_eq : (box26365_14_gram52_left.bind (run row26365Orientation.signs 32 0xb486b476b674b483b382b472b372b6a1b681b281b287b1a6b1a5a16587b2b692b972b932b53265a1b321532182b7b287b1a6b1a5a165529387b2b692b382b972b53265a18761532182b7b287a186a16561945293916265a18761a82153217140a186a1657194619487647364659352939162764271427042532191409130529374926392964290428432a82132402140)) = box26365_14_gram53_run0 := by decide +kernel

private def box26365_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram53_run0.bind (run row26365Orientation.signs 32 0xb486b476b674b483b382b472b372b6a1b681b281b287b1a6b1a5a16587b2b692b972b932b53265a1b321532182b7b287b1a6b1a5a165529387b2b692b382b972b53265a18761532182b7b287a186a165))).map Grid.toRows)
private def box26365_14_gram53_run32 : Option (Grid 12) := box26365_14_gram53_run32Rows.map Grid.ofRows
private theorem box26365_14_gram53_run32_eq : (box26365_14_gram53_run0.bind (run row26365Orientation.signs 32 0xb486b476b674b483b382b472b372b6a1b681b281b287b1a6b1a5a16587b2b692b972b932b53265a1b321532182b7b287b1a6b1a5a165529387b2b692b382b972b53265a18761532182b7b287a186a165)) = box26365_14_gram53_run32 := by decide +kernel

private def box26365_14_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram53_run32.bind (run row26365Orientation.signs 8 0xb486b476b674b483b382b472b372b6a1))).map Grid.toRows)
private def box26365_14_gram53_run64 : Option (Grid 12) := box26365_14_gram53_run64Rows.map Grid.ofRows
private theorem box26365_14_gram53_run64_eq : (box26365_14_gram53_run32.bind (run row26365Orientation.signs 8 0xb486b476b674b483b382b472b372b6a1)) = box26365_14_gram53_run64 := by decide +kernel

private theorem box26365_14_gram53_run : box26365_14_gram52_left.bind (run row26365Orientation.signs 72 0xb486b476b674b483b382b472b372b6a1b681b281b287b1a6b1a5a16587b2b692b972b932b53265a1b321532182b7b287b1a6b1a5a165529387b2b692b382b972b53265a18761532182b7b287a186a16561945293916265a18761a82153217140a186a1657194619487647364659352939162764271427042532191409130529374926392964290428432a82132402140) = box26365_14_gram53_run64 :=
  run_from_eq row26365Orientation.signs 32 40 0xb486b476b674b483b382b472b372b6a1b681b281b287b1a6b1a5a16587b2b692b972b932b53265a1b321532182b7b287b1a6b1a5a165529387b2b692b382b972b53265a18761532182b7b287a186a16561945293916265a18761a82153217140a186a1657194619487647364659352939162764271427042532191409130529374926392964290428432a82132402140 box26365_14_gram53_run0_eq (run_from_eq row26365Orientation.signs 32 8 0xb486b476b674b483b382b472b372b6a1b681b281b287b1a6b1a5a16587b2b692b972b932b53265a1b321532182b7b287b1a6b1a5a165529387b2b692b382b972b53265a18761532182b7b287a186a165 box26365_14_gram53_run32_eq (box26365_14_gram53_run64_eq))

def box26365_14_gram53 : Tree 12 := .close 72 0xb486b476b674b483b382b472b372b6a1b681b281b287b1a6b1a5a16587b2b692b972b932b53265a1b321532182b7b287b1a6b1a5a165529387b2b692b382b972b53265a18761532182b7b287a186a16561945293916265a18761a82153217140a186a1657194619487647364659352939162764271427042532191409130529374926392964290428432a82132402140
private theorem box26365_14_gram53_checked : box26365_14_gram53.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram53_run (by decide +kernel)

private def box26365_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram52_right.bind (run row26365Orientation.signs 32 0xa1656174659365a15321634071402140a186a16521946174659352937642714270426042a82132902160934063407140614091307120a297749270926092a7429642904270426042))).map Grid.toRows)
private def box26365_14_gram54_run0 : Option (Grid 12) := box26365_14_gram54_run0Rows.map Grid.ofRows
private theorem box26365_14_gram54_run0_eq : (box26365_14_gram52_right.bind (run row26365Orientation.signs 32 0xa1656174659365a15321634071402140a186a16521946174659352937642714270426042a82132902160934063407140614091307120a297749270926092a7429642904270426042)) = box26365_14_gram54_run0 := by decide +kernel

private def box26365_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram54_run0.bind (run row26365Orientation.signs 4 0xa1656174659365a1))).map Grid.toRows)
private def box26365_14_gram54_run32 : Option (Grid 12) := box26365_14_gram54_run32Rows.map Grid.ofRows
private theorem box26365_14_gram54_run32_eq : (box26365_14_gram54_run0.bind (run row26365Orientation.signs 4 0xa1656174659365a1)) = box26365_14_gram54_run32 := by decide +kernel

private theorem box26365_14_gram54_run : box26365_14_gram52_right.bind (run row26365Orientation.signs 36 0xa1656174659365a15321634071402140a186a16521946174659352937642714270426042a82132902160934063407140614091307120a297749270926092a7429642904270426042) = box26365_14_gram54_run32 :=
  run_from_eq row26365Orientation.signs 32 4 0xa1656174659365a15321634071402140a186a16521946174659352937642714270426042a82132902160934063407140614091307120a297749270926092a7429642904270426042 box26365_14_gram54_run0_eq (box26365_14_gram54_run32_eq)

def box26365_14_gram54 : Tree 12 := .close 36 0xa1656174659365a15321634071402140a186a16521946174659352937642714270426042a82132902160934063407140614091307120a297749270926092a7429642904270426042
private theorem box26365_14_gram54_checked : box26365_14_gram54.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram54_run (by decide +kernel)

def box26365_14_gram52 : Tree 12 := .split 1 0x9072 2 4 (-117888479404515) box26365_14_gram53 box26365_14_gram54
private theorem box26365_14_gram52_checked : box26365_14_gram52.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram52_run box26365_14_gram52_left_eq box26365_14_gram52_right_eq box26365_14_gram53_checked box26365_14_gram54_checked

def box26365_14_gram48 : Tree 12 := .split 1 0x3240 2 9 (-169833877480426) box26365_14_gram49 box26365_14_gram52
private theorem box26365_14_gram48_checked : box26365_14_gram48.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram47_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram48_run box26365_14_gram48_left_eq box26365_14_gram48_right_eq box26365_14_gram49_checked box26365_14_gram52_checked

private def box26365_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram47_right.bind (run row26365Orientation.signs 32 0xb274b264b483b382b472b372b681b28182613240b297b1a6a186b1a5a1658143b6826142b53265a152a1a261826132415321b9809860846073402140b287a186a165b0a46194219498648764a06465935293b4838043b382b072764270426042a821329084609340634091409130a297a165639460947364a2646593769274927092a74296429042a261))).map Grid.toRows)
private def box26365_14_gram55_run0 : Option (Grid 12) := box26365_14_gram55_run0Rows.map Grid.ofRows
private theorem box26365_14_gram55_run0_eq : (box26365_14_gram47_right.bind (run row26365Orientation.signs 32 0xb274b264b483b382b472b372b681b28182613240b297b1a6a186b1a5a1658143b6826142b53265a152a1a261826132415321b9809860846073402140b287a186a165b0a46194219498648764a06465935293b4838043b382b072764270426042a821329084609340634091409130a297a165639460947364a2646593769274927092a74296429042a261)) = box26365_14_gram55_run0 := by decide +kernel

private def box26365_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram55_run0.bind (run row26365Orientation.signs 32 0xb274b264b483b382b472b372b681b28182613240b297b1a6a186b1a5a1658143b6826142b53265a152a1a261826132415321b9809860846073402140b287a186a165b0a4619421949864))).map Grid.toRows)
private def box26365_14_gram55_run32 : Option (Grid 12) := box26365_14_gram55_run32Rows.map Grid.ofRows
private theorem box26365_14_gram55_run32_eq : (box26365_14_gram55_run0.bind (run row26365Orientation.signs 32 0xb274b264b483b382b472b372b681b28182613240b297b1a6a186b1a5a1658143b6826142b53265a152a1a261826132415321b9809860846073402140b287a186a165b0a4619421949864)) = box26365_14_gram55_run32 := by decide +kernel

private def box26365_14_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram55_run32.bind (run row26365Orientation.signs 5 0xb274b264b483b382b472))).map Grid.toRows)
private def box26365_14_gram55_run64 : Option (Grid 12) := box26365_14_gram55_run64Rows.map Grid.ofRows
private theorem box26365_14_gram55_run64_eq : (box26365_14_gram55_run32.bind (run row26365Orientation.signs 5 0xb274b264b483b382b472)) = box26365_14_gram55_run64 := by decide +kernel

private theorem box26365_14_gram55_run : box26365_14_gram47_right.bind (run row26365Orientation.signs 69 0xb274b264b483b382b472b372b681b28182613240b297b1a6a186b1a5a1658143b6826142b53265a152a1a261826132415321b9809860846073402140b287a186a165b0a46194219498648764a06465935293b4838043b382b072764270426042a821329084609340634091409130a297a165639460947364a2646593769274927092a74296429042a261) = box26365_14_gram55_run64 :=
  run_from_eq row26365Orientation.signs 32 37 0xb274b264b483b382b472b372b681b28182613240b297b1a6a186b1a5a1658143b6826142b53265a152a1a261826132415321b9809860846073402140b287a186a165b0a46194219498648764a06465935293b4838043b382b072764270426042a821329084609340634091409130a297a165639460947364a2646593769274927092a74296429042a261 box26365_14_gram55_run0_eq (run_from_eq row26365Orientation.signs 32 5 0xb274b264b483b382b472b372b681b28182613240b297b1a6a186b1a5a1658143b6826142b53265a152a1a261826132415321b9809860846073402140b287a186a165b0a4619421949864 box26365_14_gram55_run32_eq (box26365_14_gram55_run64_eq))

def box26365_14_gram55 : Tree 12 := .close 69 0xb274b264b483b382b472b372b681b28182613240b297b1a6a186b1a5a1658143b6826142b53265a152a1a261826132415321b9809860846073402140b287a186a165b0a46194219498648764a06465935293b4838043b382b072764270426042a821329084609340634091409130a297a165639460947364a2646593769274927092a74296429042a261
private theorem box26365_14_gram55_checked : box26365_14_gram55.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram55_run (by decide +kernel)

def box26365_14_gram47 : Tree 12 := .split 10 0xa18690727042a821a297a1656394659374929642 2 4 (-114139855271246) box26365_14_gram48 box26365_14_gram55
private theorem box26365_14_gram47_checked : box26365_14_gram47.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram47_run box26365_14_gram47_left_eq box26365_14_gram47_right_eq box26365_14_gram48_checked box26365_14_gram55_checked

def box26365_14_gram37 : Tree 12 := .split 1 0x6340 2 9 (-175476098089295) box26365_14_gram38 box26365_14_gram47
theorem box26365_14_gram37_checked : box26365_14_gram37.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram37_run box26365_14_gram37_left_eq box26365_14_gram37_right_eq box26365_14_gram38_checked box26365_14_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
