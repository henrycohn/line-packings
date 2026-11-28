module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box11.Bounds

/-! # Gram checks for row 27696 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram22_right.bind (run row27696Orientation.signs 1 0xa8b7))).map Grid.toRows)
private def box27696_11_gram34_run0 : Option (Grid 12) := box27696_11_gram34_run0Rows.map Grid.ofRows
private theorem box27696_11_gram34_run0_eq : (box27696_11_gram22_right.bind (run row27696Orientation.signs 1 0xa8b7)) = box27696_11_gram34_run0 := by decide +kernel

private theorem box27696_11_gram34_run : box27696_11_gram22_right.bind (run row27696Orientation.signs 1 0xa8b7) = box27696_11_gram34_run0 :=
  box27696_11_gram34_run0_eq

private def box27696_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram34_run0 0 0 6 7 (79436896650866) false).map Grid.toRows)
private def box27696_11_gram34_left : Option (Grid 12) := box27696_11_gram34_leftRows.map Grid.ofRows
private theorem box27696_11_gram34_left_eq : splitChild? row27696Orientation.signs box27696_11_gram34_run0 0 0 6 7 (79436896650866) false = box27696_11_gram34_left := by decide +kernel

private def box27696_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram34_run0 0 0 6 7 (79436896650866) true).map Grid.toRows)
private def box27696_11_gram34_right : Option (Grid 12) := box27696_11_gram34_rightRows.map Grid.ofRows
private theorem box27696_11_gram34_right_eq : splitChild? row27696Orientation.signs box27696_11_gram34_run0 0 0 6 7 (79436896650866) true = box27696_11_gram34_right := by decide +kernel

private def box27696_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram34_left.bind (run row27696Orientation.signs 8 0xa4b2a28782b7738682ba86b742b7b276))).map Grid.toRows)
private def box27696_11_gram35_run0 : Option (Grid 12) := box27696_11_gram35_run0Rows.map Grid.ofRows
private theorem box27696_11_gram35_run0_eq : (box27696_11_gram34_left.bind (run row27696Orientation.signs 8 0xa4b2a28782b7738682ba86b742b7b276)) = box27696_11_gram35_run0 := by decide +kernel

private theorem box27696_11_gram35_run : box27696_11_gram34_left.bind (run row27696Orientation.signs 8 0xa4b2a28782b7738682ba86b742b7b276) = box27696_11_gram35_run0 :=
  box27696_11_gram35_run0_eq

private def box27696_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram35_run0 0 0 7 11 (-78919347987288) false).map Grid.toRows)
private def box27696_11_gram35_left : Option (Grid 12) := box27696_11_gram35_leftRows.map Grid.ofRows
private theorem box27696_11_gram35_left_eq : splitChild? row27696Orientation.signs box27696_11_gram35_run0 0 0 7 11 (-78919347987288) false = box27696_11_gram35_left := by decide +kernel

private def box27696_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram35_run0 0 0 7 11 (-78919347987288) true).map Grid.toRows)
private def box27696_11_gram35_right : Option (Grid 12) := box27696_11_gram35_rightRows.map Grid.ofRows
private theorem box27696_11_gram35_right_eq : splitChild? row27696Orientation.signs box27696_11_gram35_run0 0 0 7 11 (-78919347987288) true = box27696_11_gram35_right := by decide +kernel

private def box27696_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram35_left.bind (run row27696Orientation.signs 19 0x63b9709460838072403143a7b3767094a2877386a365a3b8a8b7a6b786b7a4b782b797b6b376))).map Grid.toRows)
private def box27696_11_gram36_run0 : Option (Grid 12) := box27696_11_gram36_run0Rows.map Grid.ofRows
private theorem box27696_11_gram36_run0_eq : (box27696_11_gram35_left.bind (run row27696Orientation.signs 19 0x63b9709460838072403143a7b3767094a2877386a365a3b8a8b7a6b786b7a4b782b797b6b376)) = box27696_11_gram36_run0 := by decide +kernel

private theorem box27696_11_gram36_run : box27696_11_gram35_left.bind (run row27696Orientation.signs 19 0x63b9709460838072403143a7b3767094a2877386a365a3b8a8b7a6b786b7a4b782b797b6b376) = box27696_11_gram36_run0 :=
  box27696_11_gram36_run0_eq

private def box27696_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram36_run0 0 0 6 7 (70628774123131) false).map Grid.toRows)
private def box27696_11_gram36_left : Option (Grid 12) := box27696_11_gram36_leftRows.map Grid.ofRows
private theorem box27696_11_gram36_left_eq : splitChild? row27696Orientation.signs box27696_11_gram36_run0 0 0 6 7 (70628774123131) false = box27696_11_gram36_left := by decide +kernel

private def box27696_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram36_run0 0 0 6 7 (70628774123131) true).map Grid.toRows)
private def box27696_11_gram36_right : Option (Grid 12) := box27696_11_gram36_rightRows.map Grid.ofRows
private theorem box27696_11_gram36_right_eq : splitChild? row27696Orientation.signs box27696_11_gram36_run0 0 0 6 7 (70628774123131) true = box27696_11_gram36_right := by decide +kernel

private def box27696_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram36_left.bind (run row27696Orientation.signs 32 0x321021b9b1a7719692763276917661a5a195a1657194917461749163a132637032707360974071302130631095b67386b576327691766185719470949074608385637563607270624031327085ba63b943a7a9b6b5a67386b576b376a365709460839173756380727062403163b9a6b786b743a7649797b67386b3766083))).map Grid.toRows)
private def box27696_11_gram37_run0 : Option (Grid 12) := box27696_11_gram37_run0Rows.map Grid.ofRows
private theorem box27696_11_gram37_run0_eq : (box27696_11_gram36_left.bind (run row27696Orientation.signs 32 0x321021b9b1a7719692763276917661a5a195a1657194917461749163a132637032707360974071302130631095b67386b576327691766185719470949074608385637563607270624031327085ba63b943a7a9b6b5a67386b576b376a365709460839173756380727062403163b9a6b786b743a7649797b67386b3766083)) = box27696_11_gram37_run0 := by decide +kernel

private def box27696_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram37_run0.bind (run row27696Orientation.signs 31 0x321021b9b1a7719692763276917661a5a195a1657194917461749163a132637032707360974071302130631095b67386b576327691766185719470949074))).map Grid.toRows)
private def box27696_11_gram37_run32 : Option (Grid 12) := box27696_11_gram37_run32Rows.map Grid.ofRows
private theorem box27696_11_gram37_run32_eq : (box27696_11_gram37_run0.bind (run row27696Orientation.signs 31 0x321021b9b1a7719692763276917661a5a195a1657194917461749163a132637032707360974071302130631095b67386b576327691766185719470949074)) = box27696_11_gram37_run32 := by decide +kernel

private theorem box27696_11_gram37_run : box27696_11_gram36_left.bind (run row27696Orientation.signs 63 0x321021b9b1a7719692763276917661a5a195a1657194917461749163a132637032707360974071302130631095b67386b576327691766185719470949074608385637563607270624031327085ba63b943a7a9b6b5a67386b576b376a365709460839173756380727062403163b9a6b786b743a7649797b67386b3766083) = box27696_11_gram37_run32 :=
  run_from_eq row27696Orientation.signs 32 31 0x321021b9b1a7719692763276917661a5a195a1657194917461749163a132637032707360974071302130631095b67386b576327691766185719470949074608385637563607270624031327085ba63b943a7a9b6b5a67386b576b376a365709460839173756380727062403163b9a6b786b743a7649797b67386b3766083 box27696_11_gram37_run0_eq (box27696_11_gram37_run32_eq)

def box27696_11_gram37 : Tree 12 := .close 63 0x321021b9b1a7719692763276917661a5a195a1657194917461749163a132637032707360974071302130631095b67386b576327691766185719470949074608385637563607270624031327085ba63b943a7a9b6b5a67386b576b376a365709460839173756380727062403163b9a6b786b743a7649797b67386b3766083
private theorem box27696_11_gram37_checked : box27696_11_gram37.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box27696_11_gram37_run (by decide +kernel)

private def box27696_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram36_right.bind (run row27696Orientation.signs 28 0x9130917690766185917490746072706240319740713085ba43a7b5a67386709490746083807240316370a6b786b743a797b6738660727062))).map Grid.toRows)
private def box27696_11_gram38_run0 : Option (Grid 12) := box27696_11_gram38_run0Rows.map Grid.ofRows
private theorem box27696_11_gram38_run0_eq : (box27696_11_gram36_right.bind (run row27696Orientation.signs 28 0x9130917690766185917490746072706240319740713085ba43a7b5a67386709490746083807240316370a6b786b743a797b6738660727062)) = box27696_11_gram38_run0 := by decide +kernel

private theorem box27696_11_gram38_run : box27696_11_gram36_right.bind (run row27696Orientation.signs 28 0x9130917690766185917490746072706240319740713085ba43a7b5a67386709490746083807240316370a6b786b743a797b6738660727062) = box27696_11_gram38_run0 :=
  box27696_11_gram38_run0_eq

def box27696_11_gram38 : Tree 12 := .close 28 0x9130917690766185917490746072706240319740713085ba43a7b5a67386709490746083807240316370a6b786b743a797b6738660727062
private theorem box27696_11_gram38_checked : box27696_11_gram38.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box27696_11_gram38_run (by decide +kernel)

def box27696_11_gram36 : Tree 12 := .split 19 0x63b9709460838072403143a7b3767094a2877386a365a3b8a8b7a6b786b7a4b782b797b6b376 6 7 (70628774123131) box27696_11_gram37 box27696_11_gram38
private theorem box27696_11_gram36_checked : box27696_11_gram36.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box27696_11_gram36_run box27696_11_gram36_left_eq box27696_11_gram36_right_eq box27696_11_gram37_checked box27696_11_gram38_checked

private def box27696_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram35_right.bind (run row27696Orientation.signs 32 0xb096b074907460737063607270624031b49063707360763040b743a7b0769074b07360737063607270624031637073606310a4b743a77386709490746083607270624031b490637043a77386b0766185709490746083b07385637062403185ba63b943a77386b376b07660838072607263b9a3b8a4b7b5a67386b376709463b9a4b873b8a8b7a6b786b797b6b376))).map Grid.toRows)
private def box27696_11_gram39_run0 : Option (Grid 12) := box27696_11_gram39_run0Rows.map Grid.ofRows
private theorem box27696_11_gram39_run0_eq : (box27696_11_gram35_right.bind (run row27696Orientation.signs 32 0xb096b074907460737063607270624031b49063707360763040b743a7b0769074b07360737063607270624031637073606310a4b743a77386709490746083607270624031b490637043a77386b0766185709490746083b07385637062403185ba63b943a77386b376b07660838072607263b9a3b8a4b7b5a67386b376709463b9a4b873b8a8b7a6b786b797b6b376)) = box27696_11_gram39_run0 := by decide +kernel

private def box27696_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram39_run0.bind (run row27696Orientation.signs 32 0xb096b074907460737063607270624031b49063707360763040b743a7b0769074b07360737063607270624031637073606310a4b743a77386709490746083607270624031b490637043a77386b076))).map Grid.toRows)
private def box27696_11_gram39_run32 : Option (Grid 12) := box27696_11_gram39_run32Rows.map Grid.ofRows
private theorem box27696_11_gram39_run32_eq : (box27696_11_gram39_run0.bind (run row27696Orientation.signs 32 0xb096b074907460737063607270624031b49063707360763040b743a7b0769074b07360737063607270624031637073606310a4b743a77386709490746083607270624031b490637043a77386b076)) = box27696_11_gram39_run32 := by decide +kernel

private def box27696_11_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram39_run32.bind (run row27696Orientation.signs 7 0xb096b07490746073706360727062))).map Grid.toRows)
private def box27696_11_gram39_run64 : Option (Grid 12) := box27696_11_gram39_run64Rows.map Grid.ofRows
private theorem box27696_11_gram39_run64_eq : (box27696_11_gram39_run32.bind (run row27696Orientation.signs 7 0xb096b07490746073706360727062)) = box27696_11_gram39_run64 := by decide +kernel

private theorem box27696_11_gram39_run : box27696_11_gram35_right.bind (run row27696Orientation.signs 71 0xb096b074907460737063607270624031b49063707360763040b743a7b0769074b07360737063607270624031637073606310a4b743a77386709490746083607270624031b490637043a77386b0766185709490746083b07385637062403185ba63b943a77386b376b07660838072607263b9a3b8a4b7b5a67386b376709463b9a4b873b8a8b7a6b786b797b6b376) = box27696_11_gram39_run64 :=
  run_from_eq row27696Orientation.signs 32 39 0xb096b074907460737063607270624031b49063707360763040b743a7b0769074b07360737063607270624031637073606310a4b743a77386709490746083607270624031b490637043a77386b0766185709490746083b07385637062403185ba63b943a77386b376b07660838072607263b9a3b8a4b7b5a67386b376709463b9a4b873b8a8b7a6b786b797b6b376 box27696_11_gram39_run0_eq (run_from_eq row27696Orientation.signs 32 7 0xb096b074907460737063607270624031b49063707360763040b743a7b0769074b07360737063607270624031637073606310a4b743a77386709490746083607270624031b490637043a77386b076 box27696_11_gram39_run32_eq (box27696_11_gram39_run64_eq))

def box27696_11_gram39 : Tree 12 := .close 71 0xb096b074907460737063607270624031b49063707360763040b743a7b0769074b07360737063607270624031637073606310a4b743a77386709490746083607270624031b490637043a77386b0766185709490746083b07385637062403185ba63b943a77386b376b07660838072607263b9a3b8a4b7b5a67386b376709463b9a4b873b8a8b7a6b786b797b6b376
private theorem box27696_11_gram39_checked : box27696_11_gram39.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box27696_11_gram39_run (by decide +kernel)

def box27696_11_gram35 : Tree 12 := .split 8 0xa4b2a28782b7738682ba86b742b7b276 7 11 (-78919347987288) box27696_11_gram36 box27696_11_gram39
private theorem box27696_11_gram35_checked : box27696_11_gram35.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box27696_11_gram35_run box27696_11_gram35_left_eq box27696_11_gram35_right_eq box27696_11_gram36_checked box27696_11_gram39_checked

private def box27696_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram34_right.bind (run row27696Orientation.signs 9 0xa4b2a28782b782ba42b7b39797b6b576b276))).map Grid.toRows)
private def box27696_11_gram40_run0 : Option (Grid 12) := box27696_11_gram40_run0Rows.map Grid.ofRows
private theorem box27696_11_gram40_run0_eq : (box27696_11_gram34_right.bind (run row27696Orientation.signs 9 0xa4b2a28782b782ba42b7b39797b6b576b276)) = box27696_11_gram40_run0 := by decide +kernel

private theorem box27696_11_gram40_run : box27696_11_gram34_right.bind (run row27696Orientation.signs 9 0xa4b2a28782b782ba42b7b39797b6b576b276) = box27696_11_gram40_run0 :=
  box27696_11_gram40_run0_eq

private def box27696_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram40_run0 0 0 7 11 (-78919347987288) false).map Grid.toRows)
private def box27696_11_gram40_left : Option (Grid 12) := box27696_11_gram40_leftRows.map Grid.ofRows
private theorem box27696_11_gram40_left_eq : splitChild? row27696Orientation.signs box27696_11_gram40_run0 0 0 7 11 (-78919347987288) false = box27696_11_gram40_left := by decide +kernel

private def box27696_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram40_run0 0 0 7 11 (-78919347987288) true).map Grid.toRows)
private def box27696_11_gram40_right : Option (Grid 12) := box27696_11_gram40_rightRows.map Grid.ofRows
private theorem box27696_11_gram40_right_eq : splitChild? row27696Orientation.signs box27696_11_gram40_run0 0 0 7 11 (-78919347987288) true = box27696_11_gram40_right := by decide +kernel

private def box27696_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram40_left.bind (run row27696Orientation.signs 17 0x3210213032102130a28773863276618585baa3b873b8a8b786b7a4b782b797b6b376))).map Grid.toRows)
private def box27696_11_gram41_run0 : Option (Grid 12) := box27696_11_gram41_run0Rows.map Grid.ofRows
private theorem box27696_11_gram41_run0_eq : (box27696_11_gram40_left.bind (run row27696Orientation.signs 17 0x3210213032102130a28773863276618585baa3b873b8a8b786b7a4b782b797b6b376)) = box27696_11_gram41_run0 := by decide +kernel

private theorem box27696_11_gram41_run : box27696_11_gram40_left.bind (run row27696Orientation.signs 17 0x3210213032102130a28773863276618585baa3b873b8a8b786b7a4b782b797b6b376) = box27696_11_gram41_run0 :=
  box27696_11_gram41_run0_eq

private def box27696_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram41_run0 0 0 6 7 (88245019178601) false).map Grid.toRows)
private def box27696_11_gram41_left : Option (Grid 12) := box27696_11_gram41_leftRows.map Grid.ofRows
private theorem box27696_11_gram41_left_eq : splitChild? row27696Orientation.signs box27696_11_gram41_run0 0 0 6 7 (88245019178601) false = box27696_11_gram41_left := by decide +kernel

private def box27696_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram41_run0 0 0 6 7 (88245019178601) true).map Grid.toRows)
private def box27696_11_gram41_right : Option (Grid 12) := box27696_11_gram41_rightRows.map Grid.ofRows
private theorem box27696_11_gram41_right_eq : splitChild? row27696Orientation.signs box27696_11_gram41_run0 0 0 6 7 (88245019178601) true = box27696_11_gram41_right := by decide +kernel

private def box27696_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram41_left.bind (run row27696Orientation.signs 27 0x9130907691a59074a1b2b19260727062709491746083807271624031213043a7738692763276b176a395709486b782b797b67386b276))).map Grid.toRows)
private def box27696_11_gram42_run0 : Option (Grid 12) := box27696_11_gram42_run0Rows.map Grid.ofRows
private theorem box27696_11_gram42_run0_eq : (box27696_11_gram41_left.bind (run row27696Orientation.signs 27 0x9130907691a59074a1b2b19260727062709491746083807271624031213043a7738692763276b176a395709486b782b797b67386b276)) = box27696_11_gram42_run0 := by decide +kernel

private theorem box27696_11_gram42_run : box27696_11_gram41_left.bind (run row27696Orientation.signs 27 0x9130907691a59074a1b2b19260727062709491746083807271624031213043a7738692763276b176a395709486b782b797b67386b276) = box27696_11_gram42_run0 :=
  box27696_11_gram42_run0_eq

def box27696_11_gram42 : Tree 12 := .close 27 0x9130907691a59074a1b2b19260727062709491746083807271624031213043a7738692763276b176a395709486b782b797b67386b276
private theorem box27696_11_gram42_checked : box27696_11_gram42.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box27696_11_gram42_run (by decide +kernel)

private def box27696_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram41_right.bind (run row27696Orientation.signs 32 0xb187b196719661a5a19571949174a19381939173716295712130321032a991a561a5a3959174a9b2a1b2b19271622130321032a9738698769276b176a39561759174a9b27162213075baa6b786b797b695b67186b576b27692763276))).map Grid.toRows)
private def box27696_11_gram43_run0 : Option (Grid 12) := box27696_11_gram43_run0Rows.map Grid.ofRows
private theorem box27696_11_gram43_run0_eq : (box27696_11_gram41_right.bind (run row27696Orientation.signs 32 0xb187b196719661a5a19571949174a19381939173716295712130321032a991a561a5a3959174a9b2a1b2b19271622130321032a9738698769276b176a39561759174a9b27162213075baa6b786b797b695b67186b576b27692763276)) = box27696_11_gram43_run0 := by decide +kernel

private def box27696_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram43_run0.bind (run row27696Orientation.signs 14 0xb187b196719661a5a19571949174a193819391737162957121303210))).map Grid.toRows)
private def box27696_11_gram43_run32 : Option (Grid 12) := box27696_11_gram43_run32Rows.map Grid.ofRows
private theorem box27696_11_gram43_run32_eq : (box27696_11_gram43_run0.bind (run row27696Orientation.signs 14 0xb187b196719661a5a19571949174a193819391737162957121303210)) = box27696_11_gram43_run32 := by decide +kernel

private theorem box27696_11_gram43_run : box27696_11_gram41_right.bind (run row27696Orientation.signs 46 0xb187b196719661a5a19571949174a19381939173716295712130321032a991a561a5a3959174a9b2a1b2b19271622130321032a9738698769276b176a39561759174a9b27162213075baa6b786b797b695b67186b576b27692763276) = box27696_11_gram43_run32 :=
  run_from_eq row27696Orientation.signs 32 14 0xb187b196719661a5a19571949174a19381939173716295712130321032a991a561a5a3959174a9b2a1b2b19271622130321032a9738698769276b176a39561759174a9b27162213075baa6b786b797b695b67186b576b27692763276 box27696_11_gram43_run0_eq (box27696_11_gram43_run32_eq)

def box27696_11_gram43 : Tree 12 := .close 46 0xb187b196719661a5a19571949174a19381939173716295712130321032a991a561a5a3959174a9b2a1b2b19271622130321032a9738698769276b176a39561759174a9b27162213075baa6b786b797b695b67186b576b27692763276
private theorem box27696_11_gram43_checked : box27696_11_gram43.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box27696_11_gram43_run (by decide +kernel)

def box27696_11_gram41 : Tree 12 := .split 17 0x3210213032102130a28773863276618585baa3b873b8a8b786b7a4b782b797b6b376 6 7 (88245019178601) box27696_11_gram42 box27696_11_gram43
private theorem box27696_11_gram41_checked : box27696_11_gram41.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram40_left = true :=
  Tree.checkToFrom_split_eq box27696_11_gram41_run box27696_11_gram41_left_eq box27696_11_gram41_right_eq box27696_11_gram42_checked box27696_11_gram43_checked

private def box27696_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram40_right.bind (run row27696Orientation.signs 32 0x762060b9b096709690767094b07490746083607270624031b4906370974040b743a77386b0769076709490746083b0736072706243914031b490b37063709740a4b743a7738690767094917460839173b07370624031b490637097407130a3b843a77386b376b0766083b073b07270626310a3b8b376608380726072a4b77386618570948563a4b285baa8b786b782b742b797b6))).map Grid.toRows)
private def box27696_11_gram44_run0 : Option (Grid 12) := box27696_11_gram44_run0Rows.map Grid.ofRows
private theorem box27696_11_gram44_run0_eq : (box27696_11_gram40_right.bind (run row27696Orientation.signs 32 0x762060b9b096709690767094b07490746083607270624031b4906370974040b743a77386b0769076709490746083b0736072706243914031b490b37063709740a4b743a7738690767094917460839173b07370624031b490637097407130a3b843a77386b376b0766083b073b07270626310a3b8b376608380726072a4b77386618570948563a4b285baa8b786b782b742b797b6)) = box27696_11_gram44_run0 := by decide +kernel

private def box27696_11_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram44_run0.bind (run row27696Orientation.signs 32 0x762060b9b096709690767094b07490746083607270624031b4906370974040b743a77386b0769076709490746083b0736072706243914031b490b37063709740a4b743a7738690767094917460839173b0737062))).map Grid.toRows)
private def box27696_11_gram44_run32 : Option (Grid 12) := box27696_11_gram44_run32Rows.map Grid.ofRows
private theorem box27696_11_gram44_run32_eq : (box27696_11_gram44_run0.bind (run row27696Orientation.signs 32 0x762060b9b096709690767094b07490746083607270624031b4906370974040b743a77386b0769076709490746083b0736072706243914031b490b37063709740a4b743a7738690767094917460839173b0737062)) = box27696_11_gram44_run32 := by decide +kernel

private def box27696_11_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram44_run32.bind (run row27696Orientation.signs 10 0x762060b9b096709690767094b074907460836072))).map Grid.toRows)
private def box27696_11_gram44_run64 : Option (Grid 12) := box27696_11_gram44_run64Rows.map Grid.ofRows
private theorem box27696_11_gram44_run64_eq : (box27696_11_gram44_run32.bind (run row27696Orientation.signs 10 0x762060b9b096709690767094b074907460836072)) = box27696_11_gram44_run64 := by decide +kernel

private theorem box27696_11_gram44_run : box27696_11_gram40_right.bind (run row27696Orientation.signs 74 0x762060b9b096709690767094b07490746083607270624031b4906370974040b743a77386b0769076709490746083b0736072706243914031b490b37063709740a4b743a7738690767094917460839173b07370624031b490637097407130a3b843a77386b376b0766083b073b07270626310a3b8b376608380726072a4b77386618570948563a4b285baa8b786b782b742b797b6) = box27696_11_gram44_run64 :=
  run_from_eq row27696Orientation.signs 32 42 0x762060b9b096709690767094b07490746083607270624031b4906370974040b743a77386b0769076709490746083b0736072706243914031b490b37063709740a4b743a7738690767094917460839173b07370624031b490637097407130a3b843a77386b376b0766083b073b07270626310a3b8b376608380726072a4b77386618570948563a4b285baa8b786b782b742b797b6 box27696_11_gram44_run0_eq (run_from_eq row27696Orientation.signs 32 10 0x762060b9b096709690767094b07490746083607270624031b4906370974040b743a77386b0769076709490746083b0736072706243914031b490b37063709740a4b743a7738690767094917460839173b0737062 box27696_11_gram44_run32_eq (box27696_11_gram44_run64_eq))

def box27696_11_gram44 : Tree 12 := .close 74 0x762060b9b096709690767094b07490746083607270624031b4906370974040b743a77386b0769076709490746083b0736072706243914031b490b37063709740a4b743a7738690767094917460839173b07370624031b490637097407130a3b843a77386b376b0766083b073b07270626310a3b8b376608380726072a4b77386618570948563a4b285baa8b786b782b742b797b6
private theorem box27696_11_gram44_checked : box27696_11_gram44.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box27696_11_gram44_run (by decide +kernel)

def box27696_11_gram40 : Tree 12 := .split 9 0xa4b2a28782b782ba42b7b39797b6b576b276 7 11 (-78919347987288) box27696_11_gram41 box27696_11_gram44
private theorem box27696_11_gram40_checked : box27696_11_gram40.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box27696_11_gram40_run box27696_11_gram40_left_eq box27696_11_gram40_right_eq box27696_11_gram41_checked box27696_11_gram44_checked

def box27696_11_gram34 : Tree 12 := .split 1 0xa8b7 6 7 (79436896650866) box27696_11_gram35 box27696_11_gram40
theorem box27696_11_gram34_checked : box27696_11_gram34.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box27696_11_gram34_run box27696_11_gram34_left_eq box27696_11_gram34_right_eq box27696_11_gram35_checked box27696_11_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
