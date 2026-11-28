module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_12_gram568_run : box27686_12_gram567_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram567_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram567_left

private def box27686_12_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram567_left 0 0 3 7 (38275011048465) false).map Grid.toRows)
private def box27686_12_gram568_left : Option (Grid 12) := box27686_12_gram568_leftRows.map Grid.ofRows
private theorem box27686_12_gram568_left_eq : splitChild? row27686Orientation.signs box27686_12_gram567_left 0 0 3 7 (38275011048465) false = box27686_12_gram568_left := by decide +kernel

private def box27686_12_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram567_left 0 0 3 7 (38275011048465) true).map Grid.toRows)
private def box27686_12_gram568_right : Option (Grid 12) := box27686_12_gram568_rightRows.map Grid.ofRows
private theorem box27686_12_gram568_right_eq : splitChild? row27686Orientation.signs box27686_12_gram567_left 0 0 3 7 (38275011048465) true = box27686_12_gram568_right := by decide +kernel

private def box27686_12_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram568_left.bind (run row27686Orientation.signs 19 0x217380732130321021303210827381732173703287a1213032108173217387a1327070327031))).map Grid.toRows)
private def box27686_12_gram569_run0 : Option (Grid 12) := box27686_12_gram569_run0Rows.map Grid.ofRows
private theorem box27686_12_gram569_run0_eq : (box27686_12_gram568_left.bind (run row27686Orientation.signs 19 0x217380732130321021303210827381732173703287a1213032108173217387a1327070327031)) = box27686_12_gram569_run0 := by decide +kernel

private theorem box27686_12_gram569_run : box27686_12_gram568_left.bind (run row27686Orientation.signs 19 0x217380732130321021303210827381732173703287a1213032108173217387a1327070327031) = box27686_12_gram569_run0 :=
  box27686_12_gram569_run0_eq

private def box27686_12_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram569_run0 0 0 1 7 (-43329746641928) false).map Grid.toRows)
private def box27686_12_gram569_left : Option (Grid 12) := box27686_12_gram569_leftRows.map Grid.ofRows
private theorem box27686_12_gram569_left_eq : splitChild? row27686Orientation.signs box27686_12_gram569_run0 0 0 1 7 (-43329746641928) false = box27686_12_gram569_left := by decide +kernel

private def box27686_12_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram569_run0 0 0 1 7 (-43329746641928) true).map Grid.toRows)
private def box27686_12_gram569_right : Option (Grid 12) := box27686_12_gram569_rightRows.map Grid.ofRows
private theorem box27686_12_gram569_right_eq : splitChild? row27686Orientation.signs box27686_12_gram569_run0 0 0 1 7 (-43329746641928) true = box27686_12_gram569_right := by decide +kernel

private def box27686_12_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram569_left.bind (run row27686Orientation.signs 32 0x7680876086b996b860879874708386738073967263726072763287a180919781928198718471874197318490823021309810321063b8b398719481939083708382739173217386728091403191802130981032104387809492749174978382732173807376536372703287a1847197418490918021309810321084a791749783817321738073703287a175a1a47184714371983021303210))).map Grid.toRows)
private def box27686_12_gram570_run0 : Option (Grid 12) := box27686_12_gram570_run0Rows.map Grid.ofRows
private theorem box27686_12_gram570_run0_eq : (box27686_12_gram569_left.bind (run row27686Orientation.signs 32 0x7680876086b996b860879874708386738073967263726072763287a180919781928198718471874197318490823021309810321063b8b398719481939083708382739173217386728091403191802130981032104387809492749174978382732173807376536372703287a1847197418490918021309810321084a791749783817321738073703287a175a1a47184714371983021303210)) = box27686_12_gram570_run0 := by decide +kernel

private def box27686_12_gram570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram570_run0.bind (run row27686Orientation.signs 32 0x7680876086b996b860879874708386738073967263726072763287a180919781928198718471874197318490823021309810321063b8b3987194819390837083827391732173867280914031918021309810321043878094))).map Grid.toRows)
private def box27686_12_gram570_run32 : Option (Grid 12) := box27686_12_gram570_run32Rows.map Grid.ofRows
private theorem box27686_12_gram570_run32_eq : (box27686_12_gram570_run0.bind (run row27686Orientation.signs 32 0x7680876086b996b860879874708386738073967263726072763287a180919781928198718471874197318490823021309810321063b8b3987194819390837083827391732173867280914031918021309810321043878094)) = box27686_12_gram570_run32 := by decide +kernel

private def box27686_12_gram570_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram570_run32.bind (run row27686Orientation.signs 12 0x7680876086b996b860879874708386738073967263726072))).map Grid.toRows)
private def box27686_12_gram570_run64 : Option (Grid 12) := box27686_12_gram570_run64Rows.map Grid.ofRows
private theorem box27686_12_gram570_run64_eq : (box27686_12_gram570_run32.bind (run row27686Orientation.signs 12 0x7680876086b996b860879874708386738073967263726072)) = box27686_12_gram570_run64 := by decide +kernel

private theorem box27686_12_gram570_run : box27686_12_gram569_left.bind (run row27686Orientation.signs 76 0x7680876086b996b860879874708386738073967263726072763287a180919781928198718471874197318490823021309810321063b8b398719481939083708382739173217386728091403191802130981032104387809492749174978382732173807376536372703287a1847197418490918021309810321084a791749783817321738073703287a175a1a47184714371983021303210) = box27686_12_gram570_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x7680876086b996b860879874708386738073967263726072763287a180919781928198718471874197318490823021309810321063b8b398719481939083708382739173217386728091403191802130981032104387809492749174978382732173807376536372703287a1847197418490918021309810321084a791749783817321738073703287a175a1a47184714371983021303210 box27686_12_gram570_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x7680876086b996b860879874708386738073967263726072763287a180919781928198718471874197318490823021309810321063b8b3987194819390837083827391732173867280914031918021309810321043878094 box27686_12_gram570_run32_eq (box27686_12_gram570_run64_eq))

def box27686_12_gram570 : Tree 12 := .close 76 0x7680876086b996b860879874708386738073967263726072763287a180919781928198718471874197318490823021309810321063b8b398719481939083708382739173217386728091403191802130981032104387809492749174978382732173807376536372703287a1847197418490918021309810321084a791749783817321738073703287a175a1a47184714371983021303210
private theorem box27686_12_gram570_checked : box27686_12_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram569_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram570_run (by decide +kernel)

private def box27686_12_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram569_right.bind (run row27686Orientation.signs 32 0x86b996b898b69674978386736372763287a1645161209810321096b86387618791749783867381736372607276327132803287a1547182719731703163212130981032109174978321736182637298327132803287a175a1827192318621918021303210917497838173217380739832703287a18271923191809830923021303210817321738073703287a1703121303210))).map Grid.toRows)
private def box27686_12_gram571_run0 : Option (Grid 12) := box27686_12_gram571_run0Rows.map Grid.ofRows
private theorem box27686_12_gram571_run0_eq : (box27686_12_gram569_right.bind (run row27686Orientation.signs 32 0x86b996b898b69674978386736372763287a1645161209810321096b86387618791749783867381736372607276327132803287a1547182719731703163212130981032109174978321736182637298327132803287a175a1827192318621918021303210917497838173217380739832703287a18271923191809830923021303210817321738073703287a1703121303210)) = box27686_12_gram571_run0 := by decide +kernel

private def box27686_12_gram571_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram571_run0.bind (run row27686Orientation.signs 32 0x86b996b898b69674978386736372763287a1645161209810321096b86387618791749783867381736372607276327132803287a1547182719731703163212130981032109174978321736182637298327132))).map Grid.toRows)
private def box27686_12_gram571_run32 : Option (Grid 12) := box27686_12_gram571_run32Rows.map Grid.ofRows
private theorem box27686_12_gram571_run32_eq : (box27686_12_gram571_run0.bind (run row27686Orientation.signs 32 0x86b996b898b69674978386736372763287a1645161209810321096b86387618791749783867381736372607276327132803287a1547182719731703163212130981032109174978321736182637298327132)) = box27686_12_gram571_run32 := by decide +kernel

private def box27686_12_gram571_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram571_run32.bind (run row27686Orientation.signs 9 0x86b996b898b69674978386736372763287a1))).map Grid.toRows)
private def box27686_12_gram571_run64 : Option (Grid 12) := box27686_12_gram571_run64Rows.map Grid.ofRows
private theorem box27686_12_gram571_run64_eq : (box27686_12_gram571_run32.bind (run row27686Orientation.signs 9 0x86b996b898b69674978386736372763287a1)) = box27686_12_gram571_run64 := by decide +kernel

private theorem box27686_12_gram571_run : box27686_12_gram569_right.bind (run row27686Orientation.signs 73 0x86b996b898b69674978386736372763287a1645161209810321096b86387618791749783867381736372607276327132803287a1547182719731703163212130981032109174978321736182637298327132803287a175a1827192318621918021303210917497838173217380739832703287a18271923191809830923021303210817321738073703287a1703121303210) = box27686_12_gram571_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x86b996b898b69674978386736372763287a1645161209810321096b86387618791749783867381736372607276327132803287a1547182719731703163212130981032109174978321736182637298327132803287a175a1827192318621918021303210917497838173217380739832703287a18271923191809830923021303210817321738073703287a1703121303210 box27686_12_gram571_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x86b996b898b69674978386736372763287a1645161209810321096b86387618791749783867381736372607276327132803287a1547182719731703163212130981032109174978321736182637298327132 box27686_12_gram571_run32_eq (box27686_12_gram571_run64_eq))

def box27686_12_gram571 : Tree 12 := .close 73 0x86b996b898b69674978386736372763287a1645161209810321096b86387618791749783867381736372607276327132803287a1547182719731703163212130981032109174978321736182637298327132803287a175a1827192318621918021303210917497838173217380739832703287a18271923191809830923021303210817321738073703287a1703121303210
private theorem box27686_12_gram571_checked : box27686_12_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram569_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram571_run (by decide +kernel)

def box27686_12_gram569 : Tree 12 := .split 19 0x217380732130321021303210827381732173703287a1213032108173217387a1327070327031 1 7 (-43329746641928) box27686_12_gram570 box27686_12_gram571
private theorem box27686_12_gram569_checked : box27686_12_gram569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram568_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram569_run box27686_12_gram569_left_eq box27686_12_gram569_right_eq box27686_12_gram570_checked box27686_12_gram571_checked

private def box27686_12_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram568_right.bind (run row27686Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box27686_12_gram572_run0 : Option (Grid 12) := box27686_12_gram572_run0Rows.map Grid.ofRows
private theorem box27686_12_gram572_run0_eq : (box27686_12_gram568_right.bind (run row27686Orientation.signs 2 0x817387a1)) = box27686_12_gram572_run0 := by decide +kernel

private theorem box27686_12_gram572_run : box27686_12_gram568_right.bind (run row27686Orientation.signs 2 0x817387a1) = box27686_12_gram572_run0 :=
  box27686_12_gram572_run0_eq

private def box27686_12_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram572_run0 0 0 1 7 (-43329746641928) false).map Grid.toRows)
private def box27686_12_gram572_left : Option (Grid 12) := box27686_12_gram572_leftRows.map Grid.ofRows
private theorem box27686_12_gram572_left_eq : splitChild? row27686Orientation.signs box27686_12_gram572_run0 0 0 1 7 (-43329746641928) false = box27686_12_gram572_left := by decide +kernel

private def box27686_12_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram572_run0 0 0 1 7 (-43329746641928) true).map Grid.toRows)
private def box27686_12_gram572_right : Option (Grid 12) := box27686_12_gram572_rightRows.map Grid.ofRows
private theorem box27686_12_gram572_right_eq : splitChild? row27686Orientation.signs box27686_12_gram572_run0 0 0 1 7 (-43329746641928) true = box27686_12_gram572_right := by decide +kernel

private def box27686_12_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram572_left.bind (run row27686Orientation.signs 32 0x71949784917387a197819871847197318490981071949174819397839173807387a1809140819031849081909180981091749783807387a1984084a78173807387a1a47184717031))).map Grid.toRows)
private def box27686_12_gram573_run0 : Option (Grid 12) := box27686_12_gram573_run0Rows.map Grid.ofRows
private theorem box27686_12_gram573_run0_eq : (box27686_12_gram572_left.bind (run row27686Orientation.signs 32 0x71949784917387a197819871847197318490981071949174819397839173807387a1809140819031849081909180981091749783807387a1984084a78173807387a1a47184717031)) = box27686_12_gram573_run0 := by decide +kernel

private def box27686_12_gram573_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram573_run0.bind (run row27686Orientation.signs 4 0x71949784917387a1))).map Grid.toRows)
private def box27686_12_gram573_run32 : Option (Grid 12) := box27686_12_gram573_run32Rows.map Grid.ofRows
private theorem box27686_12_gram573_run32_eq : (box27686_12_gram573_run0.bind (run row27686Orientation.signs 4 0x71949784917387a1)) = box27686_12_gram573_run32 := by decide +kernel

private theorem box27686_12_gram573_run : box27686_12_gram572_left.bind (run row27686Orientation.signs 36 0x71949784917387a197819871847197318490981071949174819397839173807387a1809140819031849081909180981091749783807387a1984084a78173807387a1a47184717031) = box27686_12_gram573_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x71949784917387a197819871847197318490981071949174819397839173807387a1809140819031849081909180981091749783807387a1984084a78173807387a1a47184717031 box27686_12_gram573_run0_eq (box27686_12_gram573_run32_eq)

def box27686_12_gram573 : Tree 12 := .close 36 0x71949784917387a197819871847197318490981071949174819397839173807387a1809140819031849081909180981091749783807387a1984084a78173807387a1a47184717031
private theorem box27686_12_gram573_checked : box27686_12_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram572_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram573_run (by decide +kernel)

private def box27686_12_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram572_right.bind (run row27686Orientation.signs 13 0x2130321021732130321092302130321081732173213032102173))).map Grid.toRows)
private def box27686_12_gram574_run0 : Option (Grid 12) := box27686_12_gram574_run0Rows.map Grid.ofRows
private theorem box27686_12_gram574_run0_eq : (box27686_12_gram572_right.bind (run row27686Orientation.signs 13 0x2130321021732130321092302130321081732173213032102173)) = box27686_12_gram574_run0 := by decide +kernel

private theorem box27686_12_gram574_run : box27686_12_gram572_right.bind (run row27686Orientation.signs 13 0x2130321021732130321092302130321081732173213032102173) = box27686_12_gram574_run0 :=
  box27686_12_gram574_run0_eq

private def box27686_12_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram574_run0 0 0 1 10 (43329746641927) false).map Grid.toRows)
private def box27686_12_gram574_left : Option (Grid 12) := box27686_12_gram574_leftRows.map Grid.ofRows
private theorem box27686_12_gram574_left_eq : splitChild? row27686Orientation.signs box27686_12_gram574_run0 0 0 1 10 (43329746641927) false = box27686_12_gram574_left := by decide +kernel

private def box27686_12_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram574_run0 0 0 1 10 (43329746641927) true).map Grid.toRows)
private def box27686_12_gram574_right : Option (Grid 12) := box27686_12_gram574_rightRows.map Grid.ofRows
private theorem box27686_12_gram574_right_eq : splitChild? row27686Orientation.signs box27686_12_gram574_run0 0 0 1 10 (43329746641927) true = box27686_12_gram574_right := by decide +kernel

private def box27686_12_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram574_left.bind (run row27686Orientation.signs 12 0x8672b78382737653637284a1b3a884a787a175a1a471a371))).map Grid.toRows)
private def box27686_12_gram575_run0 : Option (Grid 12) := box27686_12_gram575_run0Rows.map Grid.ofRows
private theorem box27686_12_gram575_run0_eq : (box27686_12_gram574_left.bind (run row27686Orientation.signs 12 0x8672b78382737653637284a1b3a884a787a175a1a471a371)) = box27686_12_gram575_run0 := by decide +kernel

private theorem box27686_12_gram575_run : box27686_12_gram574_left.bind (run row27686Orientation.signs 12 0x8672b78382737653637284a1b3a884a787a175a1a471a371) = box27686_12_gram575_run0 :=
  box27686_12_gram575_run0_eq

private def box27686_12_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram575_run0 0 0 3 7 (50268882868830) false).map Grid.toRows)
private def box27686_12_gram575_left : Option (Grid 12) := box27686_12_gram575_leftRows.map Grid.ofRows
private theorem box27686_12_gram575_left_eq : splitChild? row27686Orientation.signs box27686_12_gram575_run0 0 0 3 7 (50268882868830) false = box27686_12_gram575_left := by decide +kernel

private def box27686_12_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram575_run0 0 0 3 7 (50268882868830) true).map Grid.toRows)
private def box27686_12_gram575_right : Option (Grid 12) := box27686_12_gram575_rightRows.map Grid.ofRows
private theorem box27686_12_gram575_right_eq : splitChild? row27686Orientation.signs box27686_12_gram575_run0 0 0 3 7 (50268882868830) true = box27686_12_gram575_right := by decide +kernel

private def box27686_12_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram575_left.bind (run row27686Orientation.signs 25 0x82b6b27686727632b7816387b184b18382736372763287a184a1637161828621849098402130321082738173217380737032))).map Grid.toRows)
private def box27686_12_gram576_run0 : Option (Grid 12) := box27686_12_gram576_run0Rows.map Grid.ofRows
private theorem box27686_12_gram576_run0_eq : (box27686_12_gram575_left.bind (run row27686Orientation.signs 25 0x82b6b27686727632b7816387b184b18382736372763287a184a1637161828621849098402130321082738173217380737032)) = box27686_12_gram576_run0 := by decide +kernel

private theorem box27686_12_gram576_run : box27686_12_gram575_left.bind (run row27686Orientation.signs 25 0x82b6b27686727632b7816387b184b18382736372763287a184a1637161828621849098402130321082738173217380737032) = box27686_12_gram576_run0 :=
  box27686_12_gram576_run0_eq

def box27686_12_gram576 : Tree 12 := .close 25 0x82b6b27686727632b7816387b184b18382736372763287a184a1637161828621849098402130321082738173217380737032
private theorem box27686_12_gram576_checked : box27686_12_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram575_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram576_run (by decide +kernel)

private def box27686_12_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram575_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b27686736372763287a1b78132106387b184867363727632637184908173807361826372703287a184a1408184909840213032106187b183867382738173217380737653637263717031))).map Grid.toRows)
private def box27686_12_gram577_run0 : Option (Grid 12) := box27686_12_gram577_run0Rows.map Grid.ofRows
private theorem box27686_12_gram577_run0_eq : (box27686_12_gram575_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b27686736372763287a1b78132106387b184867363727632637184908173807361826372703287a184a1408184909840213032106187b183867382738173217380737653637263717031)) = box27686_12_gram577_run0 := by decide +kernel

private def box27686_12_gram577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram577_run0.bind (run row27686Orientation.signs 9 0x32103287218782b6b27686736372763287a1))).map Grid.toRows)
private def box27686_12_gram577_run32 : Option (Grid 12) := box27686_12_gram577_run32Rows.map Grid.ofRows
private theorem box27686_12_gram577_run32_eq : (box27686_12_gram577_run0.bind (run row27686Orientation.signs 9 0x32103287218782b6b27686736372763287a1)) = box27686_12_gram577_run32 := by decide +kernel

private theorem box27686_12_gram577_run : box27686_12_gram575_right.bind (run row27686Orientation.signs 41 0x32103287218782b6b27686736372763287a1b78132106387b184867363727632637184908173807361826372703287a184a1408184909840213032106187b183867382738173217380737653637263717031) = box27686_12_gram577_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x32103287218782b6b27686736372763287a1b78132106387b184867363727632637184908173807361826372703287a184a1408184909840213032106187b183867382738173217380737653637263717031 box27686_12_gram577_run0_eq (box27686_12_gram577_run32_eq)

def box27686_12_gram577 : Tree 12 := .close 41 0x32103287218782b6b27686736372763287a1b78132106387b184867363727632637184908173807361826372703287a184a1408184909840213032106187b183867382738173217380737653637263717031
private theorem box27686_12_gram577_checked : box27686_12_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram575_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram577_run (by decide +kernel)

def box27686_12_gram575 : Tree 12 := .split 12 0x8672b78382737653637284a1b3a884a787a175a1a471a371 3 7 (50268882868830) box27686_12_gram576 box27686_12_gram577
private theorem box27686_12_gram575_checked : box27686_12_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram574_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram575_run box27686_12_gram575_left_eq box27686_12_gram575_right_eq box27686_12_gram576_checked box27686_12_gram577_checked

private def box27686_12_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram574_right.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_12_gram578_run0 : Option (Grid 12) := box27686_12_gram578_run0Rows.map Grid.ofRows
private theorem box27686_12_gram578_run0_eq : (box27686_12_gram574_right.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_12_gram578_run0 := by decide +kernel

private theorem box27686_12_gram578_run : box27686_12_gram574_right.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_12_gram578_run0 :=
  box27686_12_gram578_run0_eq

private def box27686_12_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram578_run0 0 0 3 7 (50268882868830) false).map Grid.toRows)
private def box27686_12_gram578_left : Option (Grid 12) := box27686_12_gram578_leftRows.map Grid.ofRows
private theorem box27686_12_gram578_left_eq : splitChild? row27686Orientation.signs box27686_12_gram578_run0 0 0 3 7 (50268882868830) false = box27686_12_gram578_left := by decide +kernel

private def box27686_12_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram578_run0 0 0 3 7 (50268882868830) true).map Grid.toRows)
private def box27686_12_gram578_right : Option (Grid 12) := box27686_12_gram578_rightRows.map Grid.ofRows
private theorem box27686_12_gram578_right_eq : splitChild? row27686Orientation.signs box27686_12_gram578_run0 0 0 3 7 (50268882868830) true = box27686_12_gram578_right := by decide +kernel

private def box27686_12_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram578_left.bind (run row27686Orientation.signs 32 0x21535362532121303210638752868673857382736372763287a163712130321081736182635287a12130321061a5a685857382735273817321738672637287a185a1857121303210827381732173765363725371))).map Grid.toRows)
private def box27686_12_gram579_run0 : Option (Grid 12) := box27686_12_gram579_run0Rows.map Grid.ofRows
private theorem box27686_12_gram579_run0_eq : (box27686_12_gram578_left.bind (run row27686Orientation.signs 32 0x21535362532121303210638752868673857382736372763287a163712130321081736182635287a12130321061a5a685857382735273817321738672637287a185a1857121303210827381732173765363725371)) = box27686_12_gram579_run0 := by decide +kernel

private def box27686_12_gram579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram579_run0.bind (run row27686Orientation.signs 10 0x2153536253212130321063875286867385738273))).map Grid.toRows)
private def box27686_12_gram579_run32 : Option (Grid 12) := box27686_12_gram579_run32Rows.map Grid.ofRows
private theorem box27686_12_gram579_run32_eq : (box27686_12_gram579_run0.bind (run row27686Orientation.signs 10 0x2153536253212130321063875286867385738273)) = box27686_12_gram579_run32 := by decide +kernel

private theorem box27686_12_gram579_run : box27686_12_gram578_left.bind (run row27686Orientation.signs 42 0x21535362532121303210638752868673857382736372763287a163712130321081736182635287a12130321061a5a685857382735273817321738672637287a185a1857121303210827381732173765363725371) = box27686_12_gram579_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x21535362532121303210638752868673857382736372763287a163712130321081736182635287a12130321061a5a685857382735273817321738672637287a185a1857121303210827381732173765363725371 box27686_12_gram579_run0_eq (box27686_12_gram579_run32_eq)

def box27686_12_gram579 : Tree 12 := .close 42 0x21535362532121303210638752868673857382736372763287a163712130321081736182635287a12130321061a5a685857382735273817321738672637287a185a1857121303210827381732173765363725371
private theorem box27686_12_gram579_checked : box27686_12_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram578_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram579_run (by decide +kernel)

private def box27686_12_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram578_right.bind (run row27686Orientation.signs 32 0x9174978391739871917497839173987191749783917386729871917497838273637298713210917497839871213032109174978391809830807376536372703287a181732173))).map Grid.toRows)
private def box27686_12_gram580_run0 : Option (Grid 12) := box27686_12_gram580_run0Rows.map Grid.ofRows
private theorem box27686_12_gram580_run0_eq : (box27686_12_gram578_right.bind (run row27686Orientation.signs 32 0x9174978391739871917497839173987191749783917386729871917497838273637298713210917497839871213032109174978391809830807376536372703287a181732173)) = box27686_12_gram580_run0 := by decide +kernel

private def box27686_12_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram580_run0.bind (run row27686Orientation.signs 3 0x917497839173))).map Grid.toRows)
private def box27686_12_gram580_run32 : Option (Grid 12) := box27686_12_gram580_run32Rows.map Grid.ofRows
private theorem box27686_12_gram580_run32_eq : (box27686_12_gram580_run0.bind (run row27686Orientation.signs 3 0x917497839173)) = box27686_12_gram580_run32 := by decide +kernel

private theorem box27686_12_gram580_run : box27686_12_gram578_right.bind (run row27686Orientation.signs 35 0x9174978391739871917497839173987191749783917386729871917497838273637298713210917497839871213032109174978391809830807376536372703287a181732173) = box27686_12_gram580_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x9174978391739871917497839173987191749783917386729871917497838273637298713210917497839871213032109174978391809830807376536372703287a181732173 box27686_12_gram580_run0_eq (box27686_12_gram580_run32_eq)

private def box27686_12_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram580_run32 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram580_left : Option (Grid 12) := box27686_12_gram580_leftRows.map Grid.ofRows
private theorem box27686_12_gram580_left_eq : splitChild? row27686Orientation.signs box27686_12_gram580_run32 0 0 1 7 (-31696927363953) false = box27686_12_gram580_left := by decide +kernel

private def box27686_12_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram580_run32 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram580_right : Option (Grid 12) := box27686_12_gram580_rightRows.map Grid.ofRows
private theorem box27686_12_gram580_right_eq : splitChild? row27686Orientation.signs box27686_12_gram580_run32 0 0 1 7 (-31696927363953) true = box27686_12_gram580_right := by decide +kernel

private def box27686_12_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram580_left.bind (run row27686Orientation.signs 32 0x7632768086b963b996b8b39886738073765396726072635287a175a1879180919871637153719271973161a5a685719491749783857352739173817387a175a1987185715371974192317031))).map Grid.toRows)
private def box27686_12_gram581_run0 : Option (Grid 12) := box27686_12_gram581_run0Rows.map Grid.ofRows
private theorem box27686_12_gram581_run0_eq : (box27686_12_gram580_left.bind (run row27686Orientation.signs 32 0x7632768086b963b996b8b39886738073765396726072635287a175a1879180919871637153719271973161a5a685719491749783857352739173817387a175a1987185715371974192317031)) = box27686_12_gram581_run0 := by decide +kernel

private def box27686_12_gram581_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram581_run0.bind (run row27686Orientation.signs 6 0x7632768086b963b996b8b398))).map Grid.toRows)
private def box27686_12_gram581_run32 : Option (Grid 12) := box27686_12_gram581_run32Rows.map Grid.ofRows
private theorem box27686_12_gram581_run32_eq : (box27686_12_gram581_run0.bind (run row27686Orientation.signs 6 0x7632768086b963b996b8b398)) = box27686_12_gram581_run32 := by decide +kernel

private theorem box27686_12_gram581_run : box27686_12_gram580_left.bind (run row27686Orientation.signs 38 0x7632768086b963b996b8b39886738073765396726072635287a175a1879180919871637153719271973161a5a685719491749783857352739173817387a175a1987185715371974192317031) = box27686_12_gram581_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x7632768086b963b996b8b39886738073765396726072635287a175a1879180919871637153719271973161a5a685719491749783857352739173817387a175a1987185715371974192317031 box27686_12_gram581_run0_eq (box27686_12_gram581_run32_eq)

def box27686_12_gram581 : Tree 12 := .close 38 0x7632768086b963b996b8b39886738073765396726072635287a175a1879180919871637153719271973161a5a685719491749783857352739173817387a175a1987185715371974192317031
private theorem box27686_12_gram581_checked : box27686_12_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram580_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram581_run (by decide +kernel)

private def box27686_12_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram580_right.bind (run row27686Orientation.signs 30 0x2186617582658673827352636182635276322130321063a886a5a685857382735273a653635287a1857153712130321052738173217375a1a3715371))).map Grid.toRows)
private def box27686_12_gram582_run0 : Option (Grid 12) := box27686_12_gram582_run0Rows.map Grid.ofRows
private theorem box27686_12_gram582_run0_eq : (box27686_12_gram580_right.bind (run row27686Orientation.signs 30 0x2186617582658673827352636182635276322130321063a886a5a685857382735273a653635287a1857153712130321052738173217375a1a3715371)) = box27686_12_gram582_run0 := by decide +kernel

private theorem box27686_12_gram582_run : box27686_12_gram580_right.bind (run row27686Orientation.signs 30 0x2186617582658673827352636182635276322130321063a886a5a685857382735273a653635287a1857153712130321052738173217375a1a3715371) = box27686_12_gram582_run0 :=
  box27686_12_gram582_run0_eq

def box27686_12_gram582 : Tree 12 := .close 30 0x2186617582658673827352636182635276322130321063a886a5a685857382735273a653635287a1857153712130321052738173217375a1a3715371
private theorem box27686_12_gram582_checked : box27686_12_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram580_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram582_run (by decide +kernel)

def box27686_12_gram580 : Tree 12 := .split 35 0x9174978391739871917497839173987191749783917386729871917497838273637298713210917497839871213032109174978391809830807376536372703287a181732173 1 7 (-31696927363953) box27686_12_gram581 box27686_12_gram582
private theorem box27686_12_gram580_checked : box27686_12_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram578_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram580_run box27686_12_gram580_left_eq box27686_12_gram580_right_eq box27686_12_gram581_checked box27686_12_gram582_checked

def box27686_12_gram578 : Tree 12 := .split 2 0x87a175a1 3 7 (50268882868830) box27686_12_gram579 box27686_12_gram580
private theorem box27686_12_gram578_checked : box27686_12_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram574_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram578_run box27686_12_gram578_left_eq box27686_12_gram578_right_eq box27686_12_gram579_checked box27686_12_gram580_checked

def box27686_12_gram574 : Tree 12 := .split 13 0x2130321021732130321092302130321081732173213032102173 1 10 (43329746641927) box27686_12_gram575 box27686_12_gram578
private theorem box27686_12_gram574_checked : box27686_12_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram572_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram574_run box27686_12_gram574_left_eq box27686_12_gram574_right_eq box27686_12_gram575_checked box27686_12_gram578_checked

def box27686_12_gram572 : Tree 12 := .split 2 0x817387a1 1 7 (-43329746641928) box27686_12_gram573 box27686_12_gram574
private theorem box27686_12_gram572_checked : box27686_12_gram572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram568_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram572_run box27686_12_gram572_left_eq box27686_12_gram572_right_eq box27686_12_gram573_checked box27686_12_gram574_checked

def box27686_12_gram568 : Tree 12 := .split 0 0x0 3 7 (38275011048465) box27686_12_gram569 box27686_12_gram572
theorem box27686_12_gram568_checked : box27686_12_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram567_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram568_run box27686_12_gram568_left_eq box27686_12_gram568_right_eq box27686_12_gram569_checked box27686_12_gram572_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
