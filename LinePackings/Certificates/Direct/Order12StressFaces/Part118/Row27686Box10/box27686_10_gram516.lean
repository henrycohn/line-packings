module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_10_gram516_run : box27686_10_gram515_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram515_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram515_left

private def box27686_10_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram515_left 0 0 3 7 (37516303597493) false).map Grid.toRows)
private def box27686_10_gram516_left : Option (Grid 12) := box27686_10_gram516_leftRows.map Grid.ofRows
private theorem box27686_10_gram516_left_eq : splitChild? row27686Orientation.signs box27686_10_gram515_left 0 0 3 7 (37516303597493) false = box27686_10_gram516_left := by decide +kernel

private def box27686_10_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram515_left 0 0 3 7 (37516303597493) true).map Grid.toRows)
private def box27686_10_gram516_right : Option (Grid 12) := box27686_10_gram516_rightRows.map Grid.ofRows
private theorem box27686_10_gram516_right_eq : splitChild? row27686Orientation.signs box27686_10_gram515_left 0 0 3 7 (37516303597493) true = box27686_10_gram516_right := by decide +kernel

private def box27686_10_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram516_left.bind (run row27686Orientation.signs 20 0x81732173807387a1213032108173217387a1213032108173217387a1213032102173327070327031))).map Grid.toRows)
private def box27686_10_gram517_run0 : Option (Grid 12) := box27686_10_gram517_run0Rows.map Grid.ofRows
private theorem box27686_10_gram517_run0_eq : (box27686_10_gram516_left.bind (run row27686Orientation.signs 20 0x81732173807387a1213032108173217387a1213032108173217387a1213032102173327070327031)) = box27686_10_gram517_run0 := by decide +kernel

private theorem box27686_10_gram517_run : box27686_10_gram516_left.bind (run row27686Orientation.signs 20 0x81732173807387a1213032108173217387a1213032108173217387a1213032102173327070327031) = box27686_10_gram517_run0 :=
  box27686_10_gram517_run0_eq

private def box27686_10_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram517_run0 0 0 1 7 (-42338082536306) false).map Grid.toRows)
private def box27686_10_gram517_left : Option (Grid 12) := box27686_10_gram517_leftRows.map Grid.ofRows
private theorem box27686_10_gram517_left_eq : splitChild? row27686Orientation.signs box27686_10_gram517_run0 0 0 1 7 (-42338082536306) false = box27686_10_gram517_left := by decide +kernel

private def box27686_10_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram517_run0 0 0 1 7 (-42338082536306) true).map Grid.toRows)
private def box27686_10_gram517_right : Option (Grid 12) := box27686_10_gram517_rightRows.map Grid.ofRows
private theorem box27686_10_gram517_right_eq : splitChild? row27686Orientation.signs box27686_10_gram517_run0 0 0 1 7 (-42338082536306) true = box27686_10_gram517_right := by decide +kernel

private def box27686_10_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram517_left.bind (run row27686Orientation.signs 32 0xa981a9719871973181909810a18771949174819390839173807387a1879180919781973181909180981071948094917497838073703287a1408184719741849091809810321084a791749783817321738073703287a1a47184717031983021303210))).map Grid.toRows)
private def box27686_10_gram518_run0 : Option (Grid 12) := box27686_10_gram518_run0Rows.map Grid.ofRows
private theorem box27686_10_gram518_run0_eq : (box27686_10_gram517_left.bind (run row27686Orientation.signs 32 0xa981a9719871973181909810a18771949174819390839173807387a1879180919781973181909180981071948094917497838073703287a1408184719741849091809810321084a791749783817321738073703287a1a47184717031983021303210)) = box27686_10_gram518_run0 := by decide +kernel

private def box27686_10_gram518_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram518_run0.bind (run row27686Orientation.signs 17 0xa981a9719871973181909810a18771949174819390839173807387a1879180919781))).map Grid.toRows)
private def box27686_10_gram518_run32 : Option (Grid 12) := box27686_10_gram518_run32Rows.map Grid.ofRows
private theorem box27686_10_gram518_run32_eq : (box27686_10_gram518_run0.bind (run row27686Orientation.signs 17 0xa981a9719871973181909810a18771949174819390839173807387a1879180919781)) = box27686_10_gram518_run32 := by decide +kernel

private theorem box27686_10_gram518_run : box27686_10_gram517_left.bind (run row27686Orientation.signs 49 0xa981a9719871973181909810a18771949174819390839173807387a1879180919781973181909180981071948094917497838073703287a1408184719741849091809810321084a791749783817321738073703287a1a47184717031983021303210) = box27686_10_gram518_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xa981a9719871973181909810a18771949174819390839173807387a1879180919781973181909180981071948094917497838073703287a1408184719741849091809810321084a791749783817321738073703287a1a47184717031983021303210 box27686_10_gram518_run0_eq (box27686_10_gram518_run32_eq)

def box27686_10_gram518 : Tree 12 := .close 49 0xa981a9719871973181909810a18771949174819390839173807387a1879180919781973181909180981071948094917497838073703287a1408184719741849091809810321084a791749783817321738073703287a1a47184717031983021303210
private theorem box27686_10_gram518_checked : box27686_10_gram518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram517_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram518_run (by decide +kernel)

private def box27686_10_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram517_right.bind (run row27686Orientation.signs 32 0x82b6b276b78386736372b362763287a182717321213032106387b276b7949783817321737632713287a1732163212130321081732173618263729832713287a182719231862173219180213032109174978382738173217376536372713287a19830923021303210817321738073703287a121303210))).map Grid.toRows)
private def box27686_10_gram519_run0 : Option (Grid 12) := box27686_10_gram519_run0Rows.map Grid.ofRows
private theorem box27686_10_gram519_run0_eq : (box27686_10_gram517_right.bind (run row27686Orientation.signs 32 0x82b6b276b78386736372b362763287a182717321213032106387b276b7949783817321737632713287a1732163212130321081732173618263729832713287a182719231862173219180213032109174978382738173217376536372713287a19830923021303210817321738073703287a121303210)) = box27686_10_gram519_run0 := by decide +kernel

private def box27686_10_gram519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram519_run0.bind (run row27686Orientation.signs 27 0x82b6b276b78386736372b362763287a182717321213032106387b276b7949783817321737632713287a1732163212130321081732173))).map Grid.toRows)
private def box27686_10_gram519_run32 : Option (Grid 12) := box27686_10_gram519_run32Rows.map Grid.ofRows
private theorem box27686_10_gram519_run32_eq : (box27686_10_gram519_run0.bind (run row27686Orientation.signs 27 0x82b6b276b78386736372b362763287a182717321213032106387b276b7949783817321737632713287a1732163212130321081732173)) = box27686_10_gram519_run32 := by decide +kernel

private theorem box27686_10_gram519_run : box27686_10_gram517_right.bind (run row27686Orientation.signs 59 0x82b6b276b78386736372b362763287a182717321213032106387b276b7949783817321737632713287a1732163212130321081732173618263729832713287a182719231862173219180213032109174978382738173217376536372713287a19830923021303210817321738073703287a121303210) = box27686_10_gram519_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x82b6b276b78386736372b362763287a182717321213032106387b276b7949783817321737632713287a1732163212130321081732173618263729832713287a182719231862173219180213032109174978382738173217376536372713287a19830923021303210817321738073703287a121303210 box27686_10_gram519_run0_eq (box27686_10_gram519_run32_eq)

def box27686_10_gram519 : Tree 12 := .close 59 0x82b6b276b78386736372b362763287a182717321213032106387b276b7949783817321737632713287a1732163212130321081732173618263729832713287a182719231862173219180213032109174978382738173217376536372713287a19830923021303210817321738073703287a121303210
private theorem box27686_10_gram519_checked : box27686_10_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram517_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram519_run (by decide +kernel)

def box27686_10_gram517 : Tree 12 := .split 20 0x81732173807387a1213032108173217387a1213032108173217387a1213032102173327070327031 1 7 (-42338082536306) box27686_10_gram518 box27686_10_gram519
private theorem box27686_10_gram517_checked : box27686_10_gram517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram516_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram517_run box27686_10_gram517_left_eq box27686_10_gram517_right_eq box27686_10_gram518_checked box27686_10_gram519_checked

private def box27686_10_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram516_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_10_gram520_run0 : Option (Grid 12) := box27686_10_gram520_run0Rows.map Grid.ofRows
private theorem box27686_10_gram520_run0_eq : (box27686_10_gram516_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_10_gram520_run0 := by decide +kernel

private theorem box27686_10_gram520_run : box27686_10_gram516_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_10_gram520_run0 :=
  box27686_10_gram520_run0_eq

private def box27686_10_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram520_run0 0 0 1 7 (-42338082536306) false).map Grid.toRows)
private def box27686_10_gram520_left : Option (Grid 12) := box27686_10_gram520_leftRows.map Grid.ofRows
private theorem box27686_10_gram520_left_eq : splitChild? row27686Orientation.signs box27686_10_gram520_run0 0 0 1 7 (-42338082536306) false = box27686_10_gram520_left := by decide +kernel

private def box27686_10_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram520_run0 0 0 1 7 (-42338082536306) true).map Grid.toRows)
private def box27686_10_gram520_right : Option (Grid 12) := box27686_10_gram520_rightRows.map Grid.ofRows
private theorem box27686_10_gram520_right_eq : splitChild? row27686Orientation.signs box27686_10_gram520_run0 0 0 1 7 (-42338082536306) true = box27686_10_gram520_right := by decide +kernel

private def box27686_10_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram520_left.bind (run row27686Orientation.signs 29 0xa871874184907194819397839173807387a18091408184719031849081909180981091749783807387a1984084a78173807387a1a47184717031))).map Grid.toRows)
private def box27686_10_gram521_run0 : Option (Grid 12) := box27686_10_gram521_run0Rows.map Grid.ofRows
private theorem box27686_10_gram521_run0_eq : (box27686_10_gram520_left.bind (run row27686Orientation.signs 29 0xa871874184907194819397839173807387a18091408184719031849081909180981091749783807387a1984084a78173807387a1a47184717031)) = box27686_10_gram521_run0 := by decide +kernel

private theorem box27686_10_gram521_run : box27686_10_gram520_left.bind (run row27686Orientation.signs 29 0xa871874184907194819397839173807387a18091408184719031849081909180981091749783807387a1984084a78173807387a1a47184717031) = box27686_10_gram521_run0 :=
  box27686_10_gram521_run0_eq

def box27686_10_gram521 : Tree 12 := .close 29 0xa871874184907194819397839173807387a18091408184719031849081909180981091749783807387a1984084a78173807387a1a47184717031
private theorem box27686_10_gram521_checked : box27686_10_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram520_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram521_run (by decide +kernel)

private def box27686_10_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram520_right.bind (run row27686Orientation.signs 16 0x32107032213032102130321021732130632032102173213032108173217387a1))).map Grid.toRows)
private def box27686_10_gram522_run0 : Option (Grid 12) := box27686_10_gram522_run0Rows.map Grid.ofRows
private theorem box27686_10_gram522_run0_eq : (box27686_10_gram520_right.bind (run row27686Orientation.signs 16 0x32107032213032102130321021732130632032102173213032108173217387a1)) = box27686_10_gram522_run0 := by decide +kernel

private theorem box27686_10_gram522_run : box27686_10_gram520_right.bind (run row27686Orientation.signs 16 0x32107032213032102130321021732130632032102173213032108173217387a1) = box27686_10_gram522_run0 :=
  box27686_10_gram522_run0_eq

private def box27686_10_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram522_run0 0 0 1 10 (42338082536305) false).map Grid.toRows)
private def box27686_10_gram522_left : Option (Grid 12) := box27686_10_gram522_leftRows.map Grid.ofRows
private theorem box27686_10_gram522_left_eq : splitChild? row27686Orientation.signs box27686_10_gram522_run0 0 0 1 10 (42338082536305) false = box27686_10_gram522_left := by decide +kernel

private def box27686_10_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram522_run0 0 0 1 10 (42338082536305) true).map Grid.toRows)
private def box27686_10_gram522_right : Option (Grid 12) := box27686_10_gram522_rightRows.map Grid.ofRows
private theorem box27686_10_gram522_right_eq : splitChild? row27686Orientation.signs box27686_10_gram522_run0 0 0 1 10 (42338082536305) true = box27686_10_gram522_right := by decide +kernel

private def box27686_10_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram522_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b276867363727632b7816387b184867363727632637184906187b7949783763240816371849098406182867263724081849098406187b183827380737653637287a184a184a78173765387a175a1a471))).map Grid.toRows)
private def box27686_10_gram523_run0 : Option (Grid 12) := box27686_10_gram523_run0Rows.map Grid.ofRows
private theorem box27686_10_gram523_run0_eq : (box27686_10_gram522_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b276867363727632b7816387b184867363727632637184906187b7949783763240816371849098406182867263724081849098406187b183827380737653637287a184a184a78173765387a175a1a471)) = box27686_10_gram523_run0 := by decide +kernel

private def box27686_10_gram523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram523_run0.bind (run row27686Orientation.signs 12 0x31203287218782b6b276867363727632b7816387b1848673))).map Grid.toRows)
private def box27686_10_gram523_run32 : Option (Grid 12) := box27686_10_gram523_run32Rows.map Grid.ofRows
private theorem box27686_10_gram523_run32_eq : (box27686_10_gram523_run0.bind (run row27686Orientation.signs 12 0x31203287218782b6b276867363727632b7816387b1848673)) = box27686_10_gram523_run32 := by decide +kernel

private theorem box27686_10_gram523_run : box27686_10_gram522_left.bind (run row27686Orientation.signs 44 0x31203287218782b6b276867363727632b7816387b184867363727632637184906187b7949783763240816371849098406182867263724081849098406187b183827380737653637287a184a184a78173765387a175a1a471) = box27686_10_gram523_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x31203287218782b6b276867363727632b7816387b184867363727632637184906187b7949783763240816371849098406182867263724081849098406187b183827380737653637287a184a184a78173765387a175a1a471 box27686_10_gram523_run0_eq (box27686_10_gram523_run32_eq)

def box27686_10_gram523 : Tree 12 := .close 44 0x31203287218782b6b276867363727632b7816387b184867363727632637184906187b7949783763240816371849098406182867263724081849098406187b183827380737653637287a184a184a78173765387a175a1a471
private theorem box27686_10_gram523_checked : box27686_10_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram522_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram523_run (by decide +kernel)

private def box27686_10_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram522_right.bind (run row27686Orientation.signs 10 0x867282737653637287a153718173765387a175a1))).map Grid.toRows)
private def box27686_10_gram524_run0 : Option (Grid 12) := box27686_10_gram524_run0Rows.map Grid.ofRows
private theorem box27686_10_gram524_run0_eq : (box27686_10_gram522_right.bind (run row27686Orientation.signs 10 0x867282737653637287a153718173765387a175a1)) = box27686_10_gram524_run0 := by decide +kernel

private theorem box27686_10_gram524_run : box27686_10_gram522_right.bind (run row27686Orientation.signs 10 0x867282737653637287a153718173765387a175a1) = box27686_10_gram524_run0 :=
  box27686_10_gram524_run0_eq

private def box27686_10_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram524_run0 0 0 3 7 (49537980528146) false).map Grid.toRows)
private def box27686_10_gram524_left : Option (Grid 12) := box27686_10_gram524_leftRows.map Grid.ofRows
private theorem box27686_10_gram524_left_eq : splitChild? row27686Orientation.signs box27686_10_gram524_run0 0 0 3 7 (49537980528146) false = box27686_10_gram524_left := by decide +kernel

private def box27686_10_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram524_run0 0 0 3 7 (49537980528146) true).map Grid.toRows)
private def box27686_10_gram524_right : Option (Grid 12) := box27686_10_gram524_rightRows.map Grid.ofRows
private theorem box27686_10_gram524_right_eq : splitChild? row27686Orientation.signs box27686_10_gram524_run0 0 0 3 7 (49537980528146) true = box27686_10_gram524_right := by decide +kernel

private def box27686_10_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram524_left.bind (run row27686Orientation.signs 22 0x53625321213063875286867385738273763287a1637132106182635286212130321082735273817321735371))).map Grid.toRows)
private def box27686_10_gram525_run0 : Option (Grid 12) := box27686_10_gram525_run0Rows.map Grid.ofRows
private theorem box27686_10_gram525_run0_eq : (box27686_10_gram524_left.bind (run row27686Orientation.signs 22 0x53625321213063875286867385738273763287a1637132106182635286212130321082735273817321735371)) = box27686_10_gram525_run0 := by decide +kernel

private theorem box27686_10_gram525_run : box27686_10_gram524_left.bind (run row27686Orientation.signs 22 0x53625321213063875286867385738273763287a1637132106182635286212130321082735273817321735371) = box27686_10_gram525_run0 :=
  box27686_10_gram525_run0_eq

def box27686_10_gram525 : Tree 12 := .close 22 0x53625321213063875286867385738273763287a1637132106182635286212130321082735273817321735371
private theorem box27686_10_gram525_checked : box27686_10_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram524_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram525_run (by decide +kernel)

private def box27686_10_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram524_right.bind (run row27686Orientation.signs 18 0x9174978391736372987132109174978398719174978387a1918098302130817321738073))).map Grid.toRows)
private def box27686_10_gram526_run0 : Option (Grid 12) := box27686_10_gram526_run0Rows.map Grid.ofRows
private theorem box27686_10_gram526_run0_eq : (box27686_10_gram524_right.bind (run row27686Orientation.signs 18 0x9174978391736372987132109174978398719174978387a1918098302130817321738073)) = box27686_10_gram526_run0 := by decide +kernel

private theorem box27686_10_gram526_run : box27686_10_gram524_right.bind (run row27686Orientation.signs 18 0x9174978391736372987132109174978398719174978387a1918098302130817321738073) = box27686_10_gram526_run0 :=
  box27686_10_gram526_run0_eq

private def box27686_10_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram526_run0 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram526_left : Option (Grid 12) := box27686_10_gram526_leftRows.map Grid.ofRows
private theorem box27686_10_gram526_left_eq : splitChild? row27686Orientation.signs box27686_10_gram526_run0 0 0 1 7 (-30660818386996) false = box27686_10_gram526_left := by decide +kernel

private def box27686_10_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram526_run0 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram526_right : Option (Grid 12) := box27686_10_gram526_rightRows.map Grid.ofRows
private theorem box27686_10_gram526_right_eq : splitChild? row27686Orientation.signs box27686_10_gram526_run0 0 0 1 7 (-30660818386996) true = box27686_10_gram526_right := by decide +kernel

private def box27686_10_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram526_left.bind (run row27686Orientation.signs 32 0x861086b961a960a996b8a08796a5a68591748193978386739573857361738073a6536072635287a175a187918091a981a081a97198718571a37163715371954197319031703161a5a68571949174978385735273917381738073765387a175a1987185715471537197417031))).map Grid.toRows)
private def box27686_10_gram527_run0 : Option (Grid 12) := box27686_10_gram527_run0Rows.map Grid.ofRows
private theorem box27686_10_gram527_run0_eq : (box27686_10_gram526_left.bind (run row27686Orientation.signs 32 0x861086b961a960a996b8a08796a5a68591748193978386739573857361738073a6536072635287a175a187918091a981a081a97198718571a37163715371954197319031703161a5a68571949174978385735273917381738073765387a175a1987185715471537197417031)) = box27686_10_gram527_run0 := by decide +kernel

private def box27686_10_gram527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram527_run0.bind (run row27686Orientation.signs 22 0x861086b961a960a996b8a08796a5a68591748193978386739573857361738073a6536072635287a175a18791))).map Grid.toRows)
private def box27686_10_gram527_run32 : Option (Grid 12) := box27686_10_gram527_run32Rows.map Grid.ofRows
private theorem box27686_10_gram527_run32_eq : (box27686_10_gram527_run0.bind (run row27686Orientation.signs 22 0x861086b961a960a996b8a08796a5a68591748193978386739573857361738073a6536072635287a175a18791)) = box27686_10_gram527_run32 := by decide +kernel

private theorem box27686_10_gram527_run : box27686_10_gram526_left.bind (run row27686Orientation.signs 54 0x861086b961a960a996b8a08796a5a68591748193978386739573857361738073a6536072635287a175a187918091a981a081a97198718571a37163715371954197319031703161a5a68571949174978385735273917381738073765387a175a1987185715471537197417031) = box27686_10_gram527_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x861086b961a960a996b8a08796a5a68591748193978386739573857361738073a6536072635287a175a187918091a981a081a97198718571a37163715371954197319031703161a5a68571949174978385735273917381738073765387a175a1987185715471537197417031 box27686_10_gram527_run0_eq (box27686_10_gram527_run32_eq)

def box27686_10_gram527 : Tree 12 := .close 54 0x861086b961a960a996b8a08796a5a68591748193978386739573857361738073a6536072635287a175a187918091a981a081a97198718571a37163715371954197319031703161a5a68571949174978385735273917381738073765387a175a1987185715471537197417031
private theorem box27686_10_gram527_checked : box27686_10_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram526_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram527_run (by decide +kernel)

private def box27686_10_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram526_right.bind (run row27686Orientation.signs 31 0x826586738573756352638562635276328571862163a8528686a5a6858573827352738173a6536352615287a185715371321052738173217375a1a3715371))).map Grid.toRows)
private def box27686_10_gram528_run0 : Option (Grid 12) := box27686_10_gram528_run0Rows.map Grid.ofRows
private theorem box27686_10_gram528_run0_eq : (box27686_10_gram526_right.bind (run row27686Orientation.signs 31 0x826586738573756352638562635276328571862163a8528686a5a6858573827352738173a6536352615287a185715371321052738173217375a1a3715371)) = box27686_10_gram528_run0 := by decide +kernel

private theorem box27686_10_gram528_run : box27686_10_gram526_right.bind (run row27686Orientation.signs 31 0x826586738573756352638562635276328571862163a8528686a5a6858573827352738173a6536352615287a185715371321052738173217375a1a3715371) = box27686_10_gram528_run0 :=
  box27686_10_gram528_run0_eq

def box27686_10_gram528 : Tree 12 := .close 31 0x826586738573756352638562635276328571862163a8528686a5a6858573827352738173a6536352615287a185715371321052738173217375a1a3715371
private theorem box27686_10_gram528_checked : box27686_10_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram526_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram528_run (by decide +kernel)

def box27686_10_gram526 : Tree 12 := .split 18 0x9174978391736372987132109174978398719174978387a1918098302130817321738073 1 7 (-30660818386996) box27686_10_gram527 box27686_10_gram528
private theorem box27686_10_gram526_checked : box27686_10_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram524_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram526_run box27686_10_gram526_left_eq box27686_10_gram526_right_eq box27686_10_gram527_checked box27686_10_gram528_checked

def box27686_10_gram524 : Tree 12 := .split 10 0x867282737653637287a153718173765387a175a1 3 7 (49537980528146) box27686_10_gram525 box27686_10_gram526
private theorem box27686_10_gram524_checked : box27686_10_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram522_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram524_run box27686_10_gram524_left_eq box27686_10_gram524_right_eq box27686_10_gram525_checked box27686_10_gram526_checked

def box27686_10_gram522 : Tree 12 := .split 16 0x32107032213032102130321021732130632032102173213032108173217387a1 1 10 (42338082536305) box27686_10_gram523 box27686_10_gram524
private theorem box27686_10_gram522_checked : box27686_10_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram520_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram522_run box27686_10_gram522_left_eq box27686_10_gram522_right_eq box27686_10_gram523_checked box27686_10_gram524_checked

def box27686_10_gram520 : Tree 12 := .split 2 0x32707031 1 7 (-42338082536306) box27686_10_gram521 box27686_10_gram522
private theorem box27686_10_gram520_checked : box27686_10_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram516_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram520_run box27686_10_gram520_left_eq box27686_10_gram520_right_eq box27686_10_gram521_checked box27686_10_gram522_checked

def box27686_10_gram516 : Tree 12 := .split 0 0x0 3 7 (37516303597493) box27686_10_gram517 box27686_10_gram520
theorem box27686_10_gram516_checked : box27686_10_gram516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram515_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram516_run box27686_10_gram516_left_eq box27686_10_gram516_right_eq box27686_10_gram517_checked box27686_10_gram520_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
