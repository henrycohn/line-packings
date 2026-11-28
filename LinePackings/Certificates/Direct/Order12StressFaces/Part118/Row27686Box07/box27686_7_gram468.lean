module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_7_gram468_run : box27686_7_gram467_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram467_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram467_left

private def box27686_7_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram467_left 0 0 3 7 (36385210052191) false).map Grid.toRows)
private def box27686_7_gram468_left : Option (Grid 12) := box27686_7_gram468_leftRows.map Grid.ofRows
private theorem box27686_7_gram468_left_eq : splitChild? row27686Orientation.signs box27686_7_gram467_left 0 0 3 7 (36385210052191) false = box27686_7_gram468_left := by decide +kernel

private def box27686_7_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram467_left 0 0 3 7 (36385210052191) true).map Grid.toRows)
private def box27686_7_gram468_right : Option (Grid 12) := box27686_7_gram468_rightRows.map Grid.ofRows
private theorem box27686_7_gram468_right_eq : splitChild? row27686Orientation.signs box27686_7_gram467_left 0 0 3 7 (36385210052191) true = box27686_7_gram468_right := by decide +kernel

private def box27686_7_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram468_left.bind (run row27686Orientation.signs 31 0x21303210217380737032213032102173213032108173217387a1213032108273213032108173217387a132108173217387a1923021303210217370313270))).map Grid.toRows)
private def box27686_7_gram469_run0 : Option (Grid 12) := box27686_7_gram469_run0Rows.map Grid.ofRows
private theorem box27686_7_gram469_run0_eq : (box27686_7_gram468_left.bind (run row27686Orientation.signs 31 0x21303210217380737032213032102173213032108173217387a1213032108273213032108173217387a132108173217387a1923021303210217370313270)) = box27686_7_gram469_run0 := by decide +kernel

private theorem box27686_7_gram469_run : box27686_7_gram468_left.bind (run row27686Orientation.signs 31 0x21303210217380737032213032102173213032108173217387a1213032108273213032108173217387a132108173217387a1923021303210217370313270) = box27686_7_gram469_run0 :=
  box27686_7_gram469_run0_eq

private def box27686_7_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram469_run0 0 0 1 7 (-40853768433246) false).map Grid.toRows)
private def box27686_7_gram469_left : Option (Grid 12) := box27686_7_gram469_leftRows.map Grid.ofRows
private theorem box27686_7_gram469_left_eq : splitChild? row27686Orientation.signs box27686_7_gram469_run0 0 0 1 7 (-40853768433246) false = box27686_7_gram469_left := by decide +kernel

private def box27686_7_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram469_run0 0 0 1 7 (-40853768433246) true).map Grid.toRows)
private def box27686_7_gram469_right : Option (Grid 12) := box27686_7_gram469_rightRows.map Grid.ofRows
private theorem box27686_7_gram469_right_eq : splitChild? row27686Orientation.signs box27686_7_gram469_run0 0 0 1 7 (-40853768433246) true = box27686_7_gram469_right := by decide +kernel

private def box27686_7_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram469_left.bind (run row27686Orientation.signs 25 0x87a1879197318190918098107194809490849174978340818471974184909180981084a791749783807387a1a47184719830))).map Grid.toRows)
private def box27686_7_gram470_run0 : Option (Grid 12) := box27686_7_gram470_run0Rows.map Grid.ofRows
private theorem box27686_7_gram470_run0_eq : (box27686_7_gram469_left.bind (run row27686Orientation.signs 25 0x87a1879197318190918098107194809490849174978340818471974184909180981084a791749783807387a1a47184719830)) = box27686_7_gram470_run0 := by decide +kernel

private theorem box27686_7_gram470_run : box27686_7_gram469_left.bind (run row27686Orientation.signs 25 0x87a1879197318190918098107194809490849174978340818471974184909180981084a791749783807387a1a47184719830) = box27686_7_gram470_run0 :=
  box27686_7_gram470_run0_eq

def box27686_7_gram470 : Tree 12 := .close 25 0x87a1879197318190918098107194809490849174978340818471974184909180981084a791749783807387a1a47184719830
private theorem box27686_7_gram470_checked : box27686_7_gram470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram469_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram470_run (by decide +kernel)

private def box27686_7_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram469_right.bind (run row27686Orientation.signs 32 0x819798b6967491749783867363727632713287a16451973173216321213061209810321096b891749783817321736182637260729832713287a1547182719231703186217321918098302130712032109174978381732173807376536372703287a175a1827132717031983021303210))).map Grid.toRows)
private def box27686_7_gram471_run0 : Option (Grid 12) := box27686_7_gram471_run0Rows.map Grid.ofRows
private theorem box27686_7_gram471_run0_eq : (box27686_7_gram469_right.bind (run row27686Orientation.signs 32 0x819798b6967491749783867363727632713287a16451973173216321213061209810321096b891749783817321736182637260729832713287a1547182719231703186217321918098302130712032109174978381732173807376536372703287a175a1827132717031983021303210)) = box27686_7_gram471_run0 := by decide +kernel

private def box27686_7_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram471_run0.bind (run row27686Orientation.signs 24 0x819798b6967491749783867363727632713287a16451973173216321213061209810321096b891749783817321736182))).map Grid.toRows)
private def box27686_7_gram471_run32 : Option (Grid 12) := box27686_7_gram471_run32Rows.map Grid.ofRows
private theorem box27686_7_gram471_run32_eq : (box27686_7_gram471_run0.bind (run row27686Orientation.signs 24 0x819798b6967491749783867363727632713287a16451973173216321213061209810321096b891749783817321736182)) = box27686_7_gram471_run32 := by decide +kernel

private theorem box27686_7_gram471_run : box27686_7_gram469_right.bind (run row27686Orientation.signs 56 0x819798b6967491749783867363727632713287a16451973173216321213061209810321096b891749783817321736182637260729832713287a1547182719231703186217321918098302130712032109174978381732173807376536372703287a175a1827132717031983021303210) = box27686_7_gram471_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x819798b6967491749783867363727632713287a16451973173216321213061209810321096b891749783817321736182637260729832713287a1547182719231703186217321918098302130712032109174978381732173807376536372703287a175a1827132717031983021303210 box27686_7_gram471_run0_eq (box27686_7_gram471_run32_eq)

def box27686_7_gram471 : Tree 12 := .close 56 0x819798b6967491749783867363727632713287a16451973173216321213061209810321096b891749783817321736182637260729832713287a1547182719231703186217321918098302130712032109174978381732173807376536372703287a175a1827132717031983021303210
private theorem box27686_7_gram471_checked : box27686_7_gram471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram469_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram471_run (by decide +kernel)

def box27686_7_gram469 : Tree 12 := .split 31 0x21303210217380737032213032102173213032108173217387a1213032108273213032108173217387a132108173217387a1923021303210217370313270 1 7 (-40853768433246) box27686_7_gram470 box27686_7_gram471
private theorem box27686_7_gram469_checked : box27686_7_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram468_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram469_run box27686_7_gram469_left_eq box27686_7_gram469_right_eq box27686_7_gram470_checked box27686_7_gram471_checked

private def box27686_7_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram468_right.bind (run row27686Orientation.signs 17 0x2130321081732173807332102173703287a121303210217332702130703270313270))).map Grid.toRows)
private def box27686_7_gram472_run0 : Option (Grid 12) := box27686_7_gram472_run0Rows.map Grid.ofRows
private theorem box27686_7_gram472_run0_eq : (box27686_7_gram468_right.bind (run row27686Orientation.signs 17 0x2130321081732173807332102173703287a121303210217332702130703270313270)) = box27686_7_gram472_run0 := by decide +kernel

private theorem box27686_7_gram472_run : box27686_7_gram468_right.bind (run row27686Orientation.signs 17 0x2130321081732173807332102173703287a121303210217332702130703270313270) = box27686_7_gram472_run0 :=
  box27686_7_gram472_run0_eq

private def box27686_7_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram472_run0 0 0 1 7 (-40853768433246) false).map Grid.toRows)
private def box27686_7_gram472_left : Option (Grid 12) := box27686_7_gram472_leftRows.map Grid.ofRows
private theorem box27686_7_gram472_left_eq : splitChild? row27686Orientation.signs box27686_7_gram472_run0 0 0 1 7 (-40853768433246) false = box27686_7_gram472_left := by decide +kernel

private def box27686_7_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram472_run0 0 0 1 7 (-40853768433246) true).map Grid.toRows)
private def box27686_7_gram472_right : Option (Grid 12) := box27686_7_gram472_rightRows.map Grid.ofRows
private theorem box27686_7_gram472_right_eq : splitChild? row27686Orientation.signs box27686_7_gram472_run0 0 0 1 7 (-40853768433246) true = box27686_7_gram472_right := by decide +kernel

private def box27686_7_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram472_left.bind (run row27686Orientation.signs 29 0x719497848493917387a143919781847143719731819091809810718491748174978384718490981084a791749783807387a1a471847170319830))).map Grid.toRows)
private def box27686_7_gram473_run0 : Option (Grid 12) := box27686_7_gram473_run0Rows.map Grid.ofRows
private theorem box27686_7_gram473_run0_eq : (box27686_7_gram472_left.bind (run row27686Orientation.signs 29 0x719497848493917387a143919781847143719731819091809810718491748174978384718490981084a791749783807387a1a471847170319830)) = box27686_7_gram473_run0 := by decide +kernel

private theorem box27686_7_gram473_run : box27686_7_gram472_left.bind (run row27686Orientation.signs 29 0x719497848493917387a143919781847143719731819091809810718491748174978384718490981084a791749783807387a1a471847170319830) = box27686_7_gram473_run0 :=
  box27686_7_gram473_run0_eq

def box27686_7_gram473 : Tree 12 := .close 29 0x719497848493917387a143919781847143719731819091809810718491748174978384718490981084a791749783807387a1a471847170319830
private theorem box27686_7_gram473_checked : box27686_7_gram473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram472_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram473_run (by decide +kernel)

private def box27686_7_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram472_right.bind (run row27686Orientation.signs 25 0x637221303210765363727032849098302130321021303210213032108173217387a1213032108173217375a1847121303210))).map Grid.toRows)
private def box27686_7_gram474_run0 : Option (Grid 12) := box27686_7_gram474_run0Rows.map Grid.ofRows
private theorem box27686_7_gram474_run0_eq : (box27686_7_gram472_right.bind (run row27686Orientation.signs 25 0x637221303210765363727032849098302130321021303210213032108173217387a1213032108173217375a1847121303210)) = box27686_7_gram474_run0 := by decide +kernel

private theorem box27686_7_gram474_run : box27686_7_gram472_right.bind (run row27686Orientation.signs 25 0x637221303210765363727032849098302130321021303210213032108173217387a1213032108173217375a1847121303210) = box27686_7_gram474_run0 :=
  box27686_7_gram474_run0_eq

private def box27686_7_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram474_run0 0 0 1 10 (40853768433245) false).map Grid.toRows)
private def box27686_7_gram474_left : Option (Grid 12) := box27686_7_gram474_leftRows.map Grid.ofRows
private theorem box27686_7_gram474_left_eq : splitChild? row27686Orientation.signs box27686_7_gram474_run0 0 0 1 10 (40853768433245) false = box27686_7_gram474_left := by decide +kernel

private def box27686_7_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram474_run0 0 0 1 10 (40853768433245) true).map Grid.toRows)
private def box27686_7_gram474_right : Option (Grid 12) := box27686_7_gram474_rightRows.map Grid.ofRows
private theorem box27686_7_gram474_right_eq : splitChild? row27686Orientation.signs box27686_7_gram474_run0 0 0 1 10 (40853768433245) true = box27686_7_gram474_right := by decide +kernel

private def box27686_7_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram474_left.bind (run row27686Orientation.signs 32 0x82b6b276867363727632b7816387b184867363727632637184909840b7949783b183618286726372763284a1408163718490984084a7618782738073765387a175a1a471))).map Grid.toRows)
private def box27686_7_gram475_run0 : Option (Grid 12) := box27686_7_gram475_run0Rows.map Grid.ofRows
private theorem box27686_7_gram475_run0_eq : (box27686_7_gram474_left.bind (run row27686Orientation.signs 32 0x82b6b276867363727632b7816387b184867363727632637184909840b7949783b183618286726372763284a1408163718490984084a7618782738073765387a175a1a471)) = box27686_7_gram475_run0 := by decide +kernel

private def box27686_7_gram475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram475_run0.bind (run row27686Orientation.signs 2 0x82b6b276))).map Grid.toRows)
private def box27686_7_gram475_run32 : Option (Grid 12) := box27686_7_gram475_run32Rows.map Grid.ofRows
private theorem box27686_7_gram475_run32_eq : (box27686_7_gram475_run0.bind (run row27686Orientation.signs 2 0x82b6b276)) = box27686_7_gram475_run32 := by decide +kernel

private theorem box27686_7_gram475_run : box27686_7_gram474_left.bind (run row27686Orientation.signs 34 0x82b6b276867363727632b7816387b184867363727632637184909840b7949783b183618286726372763284a1408163718490984084a7618782738073765387a175a1a471) = box27686_7_gram475_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x82b6b276867363727632b7816387b184867363727632637184909840b7949783b183618286726372763284a1408163718490984084a7618782738073765387a175a1a471 box27686_7_gram475_run0_eq (box27686_7_gram475_run32_eq)

def box27686_7_gram475 : Tree 12 := .close 34 0x82b6b276867363727632b7816387b184867363727632637184909840b7949783b183618286726372763284a1408163718490984084a7618782738073765387a175a1a471
private theorem box27686_7_gram475_checked : box27686_7_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram474_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram475_run (by decide +kernel)

private def box27686_7_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram474_right.bind (run row27686Orientation.signs 2 0x765375a1))).map Grid.toRows)
private def box27686_7_gram476_run0 : Option (Grid 12) := box27686_7_gram476_run0Rows.map Grid.ofRows
private theorem box27686_7_gram476_run0_eq : (box27686_7_gram474_right.bind (run row27686Orientation.signs 2 0x765375a1)) = box27686_7_gram476_run0 := by decide +kernel

private theorem box27686_7_gram476_run : box27686_7_gram474_right.bind (run row27686Orientation.signs 2 0x765375a1) = box27686_7_gram476_run0 :=
  box27686_7_gram476_run0_eq

private def box27686_7_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram476_run0 0 0 3 7 (48448096960337) false).map Grid.toRows)
private def box27686_7_gram476_left : Option (Grid 12) := box27686_7_gram476_leftRows.map Grid.ofRows
private theorem box27686_7_gram476_left_eq : splitChild? row27686Orientation.signs box27686_7_gram476_run0 0 0 3 7 (48448096960337) false = box27686_7_gram476_left := by decide +kernel

private def box27686_7_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram476_run0 0 0 3 7 (48448096960337) true).map Grid.toRows)
private def box27686_7_gram476_right : Option (Grid 12) := box27686_7_gram476_rightRows.map Grid.ofRows
private theorem box27686_7_gram476_right_eq : splitChild? row27686Orientation.signs box27686_7_gram476_run0 0 0 3 7 (48448096960337) true = box27686_7_gram476_right := by decide +kernel

private def box27686_7_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram476_left.bind (run row27686Orientation.signs 29 0x21866175867382736152763287a163a8a685a6536182635285718621867021306120321085738273527381732173807360727032a37153717031))).map Grid.toRows)
private def box27686_7_gram477_run0 : Option (Grid 12) := box27686_7_gram477_run0Rows.map Grid.ofRows
private theorem box27686_7_gram477_run0_eq : (box27686_7_gram476_left.bind (run row27686Orientation.signs 29 0x21866175867382736152763287a163a8a685a6536182635285718621867021306120321085738273527381732173807360727032a37153717031)) = box27686_7_gram477_run0 := by decide +kernel

private theorem box27686_7_gram477_run : box27686_7_gram476_left.bind (run row27686Orientation.signs 29 0x21866175867382736152763287a163a8a685a6536182635285718621867021306120321085738273527381732173807360727032a37153717031) = box27686_7_gram477_run0 :=
  box27686_7_gram477_run0_eq

def box27686_7_gram477 : Tree 12 := .close 29 0x21866175867382736152763287a163a8a685a6536182635285718621867021306120321085738273527381732173807360727032a37153717031
private theorem box27686_7_gram477_checked : box27686_7_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram476_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram477_run (by decide +kernel)

private def box27686_7_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram476_right.bind (run row27686Orientation.signs 29 0x715353627532638752868673763263716182867261a5a6858573827376538672635287a185a16320321085738273527381732173607253717031))).map Grid.toRows)
private def box27686_7_gram478_run0 : Option (Grid 12) := box27686_7_gram478_run0Rows.map Grid.ofRows
private theorem box27686_7_gram478_run0_eq : (box27686_7_gram476_right.bind (run row27686Orientation.signs 29 0x715353627532638752868673763263716182867261a5a6858573827376538672635287a185a16320321085738273527381732173607253717031)) = box27686_7_gram478_run0 := by decide +kernel

private theorem box27686_7_gram478_run : box27686_7_gram476_right.bind (run row27686Orientation.signs 29 0x715353627532638752868673763263716182867261a5a6858573827376538672635287a185a16320321085738273527381732173607253717031) = box27686_7_gram478_run0 :=
  box27686_7_gram478_run0_eq

def box27686_7_gram478 : Tree 12 := .close 29 0x715353627532638752868673763263716182867261a5a6858573827376538672635287a185a16320321085738273527381732173607253717031
private theorem box27686_7_gram478_checked : box27686_7_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram476_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram478_run (by decide +kernel)

def box27686_7_gram476 : Tree 12 := .split 2 0x765375a1 3 7 (48448096960337) box27686_7_gram477 box27686_7_gram478
private theorem box27686_7_gram476_checked : box27686_7_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram474_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram476_run box27686_7_gram476_left_eq box27686_7_gram476_right_eq box27686_7_gram477_checked box27686_7_gram478_checked

def box27686_7_gram474 : Tree 12 := .split 25 0x637221303210765363727032849098302130321021303210213032108173217387a1213032108173217375a1847121303210 1 10 (40853768433245) box27686_7_gram475 box27686_7_gram476
private theorem box27686_7_gram474_checked : box27686_7_gram474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram472_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram474_run box27686_7_gram474_left_eq box27686_7_gram474_right_eq box27686_7_gram475_checked box27686_7_gram476_checked

def box27686_7_gram472 : Tree 12 := .split 17 0x2130321081732173807332102173703287a121303210217332702130703270313270 1 7 (-40853768433246) box27686_7_gram473 box27686_7_gram474
private theorem box27686_7_gram472_checked : box27686_7_gram472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram468_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram472_run box27686_7_gram472_left_eq box27686_7_gram472_right_eq box27686_7_gram473_checked box27686_7_gram474_checked

def box27686_7_gram468 : Tree 12 := .split 0 0x0 3 7 (36385210052191) box27686_7_gram469 box27686_7_gram472
theorem box27686_7_gram468_checked : box27686_7_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram467_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram468_run box27686_7_gram468_left_eq box27686_7_gram468_right_eq box27686_7_gram469_checked box27686_7_gram472_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
