module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_11_gram561_run : box27686_11_gram549_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram549_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram549_right

private def box27686_11_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram549_right 0 0 1 7 (-42833702452091) false).map Grid.toRows)
private def box27686_11_gram561_left : Option (Grid 12) := box27686_11_gram561_leftRows.map Grid.ofRows
private theorem box27686_11_gram561_left_eq : splitChild? row27686Orientation.signs box27686_11_gram549_right 0 0 1 7 (-42833702452091) false = box27686_11_gram561_left := by decide +kernel

private def box27686_11_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram549_right 0 0 1 7 (-42833702452091) true).map Grid.toRows)
private def box27686_11_gram561_right : Option (Grid 12) := box27686_11_gram561_rightRows.map Grid.ofRows
private theorem box27686_11_gram561_right_eq : splitChild? row27686Orientation.signs box27686_11_gram549_right 0 0 1 7 (-42833702452091) true = box27686_11_gram561_right := by decide +kernel

private def box27686_11_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram561_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_11_gram562_run0 : Option (Grid 12) := box27686_11_gram562_run0Rows.map Grid.ofRows
private theorem box27686_11_gram562_run0_eq : (box27686_11_gram561_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_11_gram562_run0 := by decide +kernel

private theorem box27686_11_gram562_run : box27686_11_gram561_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_11_gram562_run0 :=
  box27686_11_gram562_run0_eq

private def box27686_11_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram562_run0 0 0 1 10 (89453929917238) false).map Grid.toRows)
private def box27686_11_gram562_left : Option (Grid 12) := box27686_11_gram562_leftRows.map Grid.ofRows
private theorem box27686_11_gram562_left_eq : splitChild? row27686Orientation.signs box27686_11_gram562_run0 0 0 1 10 (89453929917238) false = box27686_11_gram562_left := by decide +kernel

private def box27686_11_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram562_run0 0 0 1 10 (89453929917238) true).map Grid.toRows)
private def box27686_11_gram562_right : Option (Grid 12) := box27686_11_gram562_rightRows.map Grid.ofRows
private theorem box27686_11_gram562_right_eq : splitChild? row27686Orientation.signs box27686_11_gram562_run0 0 0 1 10 (89453929917238) true = box27686_11_gram562_right := by decide +kernel

private def box27686_11_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram562_left.bind (run row27686Orientation.signs 32 0x91848174917387a19781987184719731849098407184917481749783807387a184718741903184908193917390314031981091749783807387a180914371819391734391981091749783807387a1981091749783817387a1984084a78173807387a1a471))).map Grid.toRows)
private def box27686_11_gram563_run0 : Option (Grid 12) := box27686_11_gram563_run0Rows.map Grid.ofRows
private theorem box27686_11_gram563_run0_eq : (box27686_11_gram562_left.bind (run row27686Orientation.signs 32 0x91848174917387a19781987184719731849098407184917481749783807387a184718741903184908193917390314031981091749783807387a180914371819391734391981091749783807387a1981091749783817387a1984084a78173807387a1a471)) = box27686_11_gram563_run0 := by decide +kernel

private def box27686_11_gram563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram563_run0.bind (run row27686Orientation.signs 18 0x91848174917387a19781987184719731849098407184917481749783807387a184718741))).map Grid.toRows)
private def box27686_11_gram563_run32 : Option (Grid 12) := box27686_11_gram563_run32Rows.map Grid.ofRows
private theorem box27686_11_gram563_run32_eq : (box27686_11_gram563_run0.bind (run row27686Orientation.signs 18 0x91848174917387a19781987184719731849098407184917481749783807387a184718741)) = box27686_11_gram563_run32 := by decide +kernel

private theorem box27686_11_gram563_run : box27686_11_gram562_left.bind (run row27686Orientation.signs 50 0x91848174917387a19781987184719731849098407184917481749783807387a184718741903184908193917390314031981091749783807387a180914371819391734391981091749783807387a1981091749783817387a1984084a78173807387a1a471) = box27686_11_gram563_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x91848174917387a19781987184719731849098407184917481749783807387a184718741903184908193917390314031981091749783807387a180914371819391734391981091749783807387a1981091749783817387a1984084a78173807387a1a471 box27686_11_gram563_run0_eq (box27686_11_gram563_run32_eq)

def box27686_11_gram563 : Tree 12 := .close 50 0x91848174917387a19781987184719731849098407184917481749783807387a184718741903184908193917390314031981091749783807387a180914371819391734391981091749783807387a1981091749783817387a1984084a78173807387a1a471
private theorem box27686_11_gram563_checked : box27686_11_gram563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram562_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram563_run (by decide +kernel)

private def box27686_11_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram562_right.bind (run row27686Orientation.signs 6 0x87a143a787a375a1a471a371))).map Grid.toRows)
private def box27686_11_gram564_run0 : Option (Grid 12) := box27686_11_gram564_run0Rows.map Grid.ofRows
private theorem box27686_11_gram564_run0_eq : (box27686_11_gram562_right.bind (run row27686Orientation.signs 6 0x87a143a787a375a1a471a371)) = box27686_11_gram564_run0 := by decide +kernel

private theorem box27686_11_gram564_run : box27686_11_gram562_right.bind (run row27686Orientation.signs 6 0x87a143a787a375a1a471a371) = box27686_11_gram564_run0 :=
  box27686_11_gram564_run0_eq

private def box27686_11_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram564_run0 0 0 3 7 (49902999851959) false).map Grid.toRows)
private def box27686_11_gram564_left : Option (Grid 12) := box27686_11_gram564_leftRows.map Grid.ofRows
private theorem box27686_11_gram564_left_eq : splitChild? row27686Orientation.signs box27686_11_gram564_run0 0 0 3 7 (49902999851959) false = box27686_11_gram564_left := by decide +kernel

private def box27686_11_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram564_run0 0 0 3 7 (49902999851959) true).map Grid.toRows)
private def box27686_11_gram564_right : Option (Grid 12) := box27686_11_gram564_rightRows.map Grid.ofRows
private theorem box27686_11_gram564_right_eq : splitChild? row27686Orientation.signs box27686_11_gram564_run0 0 0 3 7 (49902999851959) true = box27686_11_gram564_right := by decide +kernel

private def box27686_11_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram564_left.bind (run row27686Orientation.signs 32 0x81732173807387a1213032108173217387a1213032109174849397838173217387a198402130321084938473817387a1403198402130321084738173217380735371437170313270))).map Grid.toRows)
private def box27686_11_gram565_run0 : Option (Grid 12) := box27686_11_gram565_run0Rows.map Grid.ofRows
private theorem box27686_11_gram565_run0_eq : (box27686_11_gram564_left.bind (run row27686Orientation.signs 32 0x81732173807387a1213032108173217387a1213032109174849397838173217387a198402130321084938473817387a1403198402130321084738173217380735371437170313270)) = box27686_11_gram565_run0 := by decide +kernel

private def box27686_11_gram565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram565_run0.bind (run row27686Orientation.signs 4 0x81732173807387a1))).map Grid.toRows)
private def box27686_11_gram565_run32 : Option (Grid 12) := box27686_11_gram565_run32Rows.map Grid.ofRows
private theorem box27686_11_gram565_run32_eq : (box27686_11_gram565_run0.bind (run row27686Orientation.signs 4 0x81732173807387a1)) = box27686_11_gram565_run32 := by decide +kernel

private theorem box27686_11_gram565_run : box27686_11_gram564_left.bind (run row27686Orientation.signs 36 0x81732173807387a1213032108173217387a1213032109174849397838173217387a198402130321084938473817387a1403198402130321084738173217380735371437170313270) = box27686_11_gram565_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x81732173807387a1213032108173217387a1213032109174849397838173217387a198402130321084938473817387a1403198402130321084738173217380735371437170313270 box27686_11_gram565_run0_eq (box27686_11_gram565_run32_eq)

private def box27686_11_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram565_run32 0 0 1 10 (101108986783525) false).map Grid.toRows)
private def box27686_11_gram565_left : Option (Grid 12) := box27686_11_gram565_leftRows.map Grid.ofRows
private theorem box27686_11_gram565_left_eq : splitChild? row27686Orientation.signs box27686_11_gram565_run32 0 0 1 10 (101108986783525) false = box27686_11_gram565_left := by decide +kernel

private def box27686_11_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram565_run32 0 0 1 10 (101108986783525) true).map Grid.toRows)
private def box27686_11_gram565_right : Option (Grid 12) := box27686_11_gram565_rightRows.map Grid.ofRows
private theorem box27686_11_gram565_right_eq : splitChild? row27686Orientation.signs box27686_11_gram565_run32 0 0 1 10 (101108986783525) true = box27686_11_gram565_right := by decide +kernel

private def box27686_11_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram565_left.bind (run row27686Orientation.signs 32 0x763276919671765197317620321063b961a960a996b8b39861a5a68571947094a97491749783857391732173a6536072635287a185a175a1a091a981a481a081a9718571a471a37153718741973190317031862184909810321061a57194709491748193978382735273917321738073a653635287a184a180915371903121309810321091749783847352739173817321738073637287a175a1a371213098103210))).map Grid.toRows)
private def box27686_11_gram566_run0 : Option (Grid 12) := box27686_11_gram566_run0Rows.map Grid.ofRows
private theorem box27686_11_gram566_run0_eq : (box27686_11_gram565_left.bind (run row27686Orientation.signs 32 0x763276919671765197317620321063b961a960a996b8b39861a5a68571947094a97491749783857391732173a6536072635287a185a175a1a091a981a481a081a9718571a471a37153718741973190317031862184909810321061a57194709491748193978382735273917321738073a653635287a184a180915371903121309810321091749783847352739173817321738073637287a175a1a371213098103210)) = box27686_11_gram566_run0 := by decide +kernel

private def box27686_11_gram566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram566_run0.bind (run row27686Orientation.signs 32 0x763276919671765197317620321063b961a960a996b8b39861a5a68571947094a97491749783857391732173a6536072635287a185a175a1a091a981a481a081a9718571a471a37153718741973190317031862184909810321061a5719470949174))).map Grid.toRows)
private def box27686_11_gram566_run32 : Option (Grid 12) := box27686_11_gram566_run32Rows.map Grid.ofRows
private theorem box27686_11_gram566_run32_eq : (box27686_11_gram566_run0.bind (run row27686Orientation.signs 32 0x763276919671765197317620321063b961a960a996b8b39861a5a68571947094a97491749783857391732173a6536072635287a185a175a1a091a981a481a081a9718571a471a37153718741973190317031862184909810321061a5719470949174)) = box27686_11_gram566_run32 := by decide +kernel

private def box27686_11_gram566_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram566_run32.bind (run row27686Orientation.signs 17 0x763276919671765197317620321063b961a960a996b8b39861a5a68571947094a974))).map Grid.toRows)
private def box27686_11_gram566_run64 : Option (Grid 12) := box27686_11_gram566_run64Rows.map Grid.ofRows
private theorem box27686_11_gram566_run64_eq : (box27686_11_gram566_run32.bind (run row27686Orientation.signs 17 0x763276919671765197317620321063b961a960a996b8b39861a5a68571947094a974)) = box27686_11_gram566_run64 := by decide +kernel

private theorem box27686_11_gram566_run : box27686_11_gram565_left.bind (run row27686Orientation.signs 81 0x763276919671765197317620321063b961a960a996b8b39861a5a68571947094a97491749783857391732173a6536072635287a185a175a1a091a981a481a081a9718571a471a37153718741973190317031862184909810321061a57194709491748193978382735273917321738073a653635287a184a180915371903121309810321091749783847352739173817321738073637287a175a1a371213098103210) = box27686_11_gram566_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x763276919671765197317620321063b961a960a996b8b39861a5a68571947094a97491749783857391732173a6536072635287a185a175a1a091a981a481a081a9718571a471a37153718741973190317031862184909810321061a57194709491748193978382735273917321738073a653635287a184a180915371903121309810321091749783847352739173817321738073637287a175a1a371213098103210 box27686_11_gram566_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x763276919671765197317620321063b961a960a996b8b39861a5a68571947094a97491749783857391732173a6536072635287a185a175a1a091a981a481a081a9718571a471a37153718741973190317031862184909810321061a5719470949174 box27686_11_gram566_run32_eq (box27686_11_gram566_run64_eq))

def box27686_11_gram566 : Tree 12 := .close 81 0x763276919671765197317620321063b961a960a996b8b39861a5a68571947094a97491749783857391732173a6536072635287a185a175a1a091a981a481a081a9718571a471a37153718741973190317031862184909810321061a57194709491748193978382735273917321738073a653635287a184a180915371903121309810321091749783847352739173817321738073637287a175a1a371213098103210
private theorem box27686_11_gram566_checked : box27686_11_gram566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram565_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram566_run (by decide +kernel)

private def box27686_11_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram565_right.bind (run row27686Orientation.signs 32 0x71969176617591749783763287a1973163b996b8b398917481939783917387a1862198408193978382739173807387a1809184719031849098402130321061a5917481939783917321738073a6537653635287a184719031984091749783527391738173807387a184a18091321084a7917497839173817387a1537198108173637287a175a1a471a371))).map Grid.toRows)
private def box27686_11_gram567_run0 : Option (Grid 12) := box27686_11_gram567_run0Rows.map Grid.ofRows
private theorem box27686_11_gram567_run0_eq : (box27686_11_gram565_right.bind (run row27686Orientation.signs 32 0x71969176617591749783763287a1973163b996b8b398917481939783917387a1862198408193978382739173807387a1809184719031849098402130321061a5917481939783917321738073a6537653635287a184719031984091749783527391738173807387a184a18091321084a7917497839173817387a1537198108173637287a175a1a471a371)) = box27686_11_gram567_run0 := by decide +kernel

private def box27686_11_gram567_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram567_run0.bind (run row27686Orientation.signs 32 0x71969176617591749783763287a1973163b996b8b398917481939783917387a1862198408193978382739173807387a1809184719031849098402130321061a591748193978391732173))).map Grid.toRows)
private def box27686_11_gram567_run32 : Option (Grid 12) := box27686_11_gram567_run32Rows.map Grid.ofRows
private theorem box27686_11_gram567_run32_eq : (box27686_11_gram567_run0.bind (run row27686Orientation.signs 32 0x71969176617591749783763287a1973163b996b8b398917481939783917387a1862198408193978382739173807387a1809184719031849098402130321061a591748193978391732173)) = box27686_11_gram567_run32 := by decide +kernel

private def box27686_11_gram567_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram567_run32.bind (run row27686Orientation.signs 5 0x71969176617591749783))).map Grid.toRows)
private def box27686_11_gram567_run64 : Option (Grid 12) := box27686_11_gram567_run64Rows.map Grid.ofRows
private theorem box27686_11_gram567_run64_eq : (box27686_11_gram567_run32.bind (run row27686Orientation.signs 5 0x71969176617591749783)) = box27686_11_gram567_run64 := by decide +kernel

private theorem box27686_11_gram567_run : box27686_11_gram565_right.bind (run row27686Orientation.signs 69 0x71969176617591749783763287a1973163b996b8b398917481939783917387a1862198408193978382739173807387a1809184719031849098402130321061a5917481939783917321738073a6537653635287a184719031984091749783527391738173807387a184a18091321084a7917497839173817387a1537198108173637287a175a1a471a371) = box27686_11_gram567_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x71969176617591749783763287a1973163b996b8b398917481939783917387a1862198408193978382739173807387a1809184719031849098402130321061a5917481939783917321738073a6537653635287a184719031984091749783527391738173807387a184a18091321084a7917497839173817387a1537198108173637287a175a1a471a371 box27686_11_gram567_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x71969176617591749783763287a1973163b996b8b398917481939783917387a1862198408193978382739173807387a1809184719031849098402130321061a591748193978391732173 box27686_11_gram567_run32_eq (box27686_11_gram567_run64_eq))

def box27686_11_gram567 : Tree 12 := .close 69 0x71969176617591749783763287a1973163b996b8b398917481939783917387a1862198408193978382739173807387a1809184719031849098402130321061a5917481939783917321738073a6537653635287a184719031984091749783527391738173807387a184a18091321084a7917497839173817387a1537198108173637287a175a1a471a371
private theorem box27686_11_gram567_checked : box27686_11_gram567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram565_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram567_run (by decide +kernel)

def box27686_11_gram565 : Tree 12 := .split 36 0x81732173807387a1213032108173217387a1213032109174849397838173217387a198402130321084938473817387a1403198402130321084738173217380735371437170313270 1 10 (101108986783525) box27686_11_gram566 box27686_11_gram567
private theorem box27686_11_gram565_checked : box27686_11_gram565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram564_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram565_run box27686_11_gram565_left_eq box27686_11_gram565_right_eq box27686_11_gram566_checked box27686_11_gram567_checked

private def box27686_11_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram564_right.bind (run row27686Orientation.signs 9 0x984084934031327098408473807343717031))).map Grid.toRows)
private def box27686_11_gram568_run0 : Option (Grid 12) := box27686_11_gram568_run0Rows.map Grid.ofRows
private theorem box27686_11_gram568_run0_eq : (box27686_11_gram564_right.bind (run row27686Orientation.signs 9 0x984084934031327098408473807343717031)) = box27686_11_gram568_run0 := by decide +kernel

private theorem box27686_11_gram568_run : box27686_11_gram564_right.bind (run row27686Orientation.signs 9 0x984084934031327098408473807343717031) = box27686_11_gram568_run0 :=
  box27686_11_gram568_run0_eq

private def box27686_11_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram568_run0 0 0 1 10 (101108986783525) false).map Grid.toRows)
private def box27686_11_gram568_left : Option (Grid 12) := box27686_11_gram568_leftRows.map Grid.ofRows
private theorem box27686_11_gram568_left_eq : splitChild? row27686Orientation.signs box27686_11_gram568_run0 0 0 1 10 (101108986783525) false = box27686_11_gram568_left := by decide +kernel

private def box27686_11_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram568_run0 0 0 1 10 (101108986783525) true).map Grid.toRows)
private def box27686_11_gram568_right : Option (Grid 12) := box27686_11_gram568_rightRows.map Grid.ofRows
private theorem box27686_11_gram568_right_eq : splitChild? row27686Orientation.signs box27686_11_gram568_run0 0 0 1 10 (101108986783525) true = box27686_11_gram568_right := by decide +kernel

private def box27686_11_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram568_left.bind (run row27686Orientation.signs 32 0x91a8a9749174819397839873917387a1a981a481a971a47197318490981071949174819397839173807387a19810917481939783917387a19810917497838173807387a1))).map Grid.toRows)
private def box27686_11_gram569_run0 : Option (Grid 12) := box27686_11_gram569_run0Rows.map Grid.ofRows
private theorem box27686_11_gram569_run0_eq : (box27686_11_gram568_left.bind (run row27686Orientation.signs 32 0x91a8a9749174819397839873917387a1a981a481a971a47197318490981071949174819397839173807387a19810917481939783917387a19810917497838173807387a1)) = box27686_11_gram569_run0 := by decide +kernel

private def box27686_11_gram569_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram569_run0.bind (run row27686Orientation.signs 2 0x91a8a974))).map Grid.toRows)
private def box27686_11_gram569_run32 : Option (Grid 12) := box27686_11_gram569_run32Rows.map Grid.ofRows
private theorem box27686_11_gram569_run32_eq : (box27686_11_gram569_run0.bind (run row27686Orientation.signs 2 0x91a8a974)) = box27686_11_gram569_run32 := by decide +kernel

private theorem box27686_11_gram569_run : box27686_11_gram568_left.bind (run row27686Orientation.signs 34 0x91a8a9749174819397839873917387a1a981a481a971a47197318490981071949174819397839173807387a19810917481939783917387a19810917497838173807387a1) = box27686_11_gram569_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x91a8a9749174819397839873917387a1a981a481a971a47197318490981071949174819397839173807387a19810917481939783917387a19810917497838173807387a1 box27686_11_gram569_run0_eq (box27686_11_gram569_run32_eq)

def box27686_11_gram569 : Tree 12 := .close 34 0x91a8a9749174819397839873917387a1a981a481a971a47197318490981071949174819397839173807387a19810917481939783917387a19810917497838173807387a1
private theorem box27686_11_gram569_checked : box27686_11_gram569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram568_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram569_run (by decide +kernel)

private def box27686_11_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram568_right.bind (run row27686Orientation.signs 11 0x917497839173817398109174978387a1817387a175a1))).map Grid.toRows)
private def box27686_11_gram570_run0 : Option (Grid 12) := box27686_11_gram570_run0Rows.map Grid.ofRows
private theorem box27686_11_gram570_run0_eq : (box27686_11_gram568_right.bind (run row27686Orientation.signs 11 0x917497839173817398109174978387a1817387a175a1)) = box27686_11_gram570_run0 := by decide +kernel

private theorem box27686_11_gram570_run : box27686_11_gram568_right.bind (run row27686Orientation.signs 11 0x917497839173817398109174978387a1817387a175a1) = box27686_11_gram570_run0 :=
  box27686_11_gram570_run0_eq

private def box27686_11_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram570_run0 0 0 1 7 (-54488759318378) false).map Grid.toRows)
private def box27686_11_gram570_left : Option (Grid 12) := box27686_11_gram570_leftRows.map Grid.ofRows
private theorem box27686_11_gram570_left_eq : splitChild? row27686Orientation.signs box27686_11_gram570_run0 0 0 1 7 (-54488759318378) false = box27686_11_gram570_left := by decide +kernel

private def box27686_11_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram570_run0 0 0 1 7 (-54488759318378) true).map Grid.toRows)
private def box27686_11_gram570_right : Option (Grid 12) := box27686_11_gram570_rightRows.map Grid.ofRows
private theorem box27686_11_gram570_right_eq : splitChild? row27686Orientation.signs box27686_11_gram570_run0 0 0 1 7 (-54488759318378) true = box27686_11_gram570_right := by decide +kernel

private def box27686_11_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram570_left.bind (run row27686Orientation.signs 32 0xa08780a47094a0849783a073807387a184a1a091809170518741a34150419031403184a0a490a940917484938193a98397839173a073807387a175a154a19871a471a371437197317031))).map Grid.toRows)
private def box27686_11_gram571_run0 : Option (Grid 12) := box27686_11_gram571_run0Rows.map Grid.ofRows
private theorem box27686_11_gram571_run0_eq : (box27686_11_gram570_left.bind (run row27686Orientation.signs 32 0xa08780a47094a0849783a073807387a184a1a091809170518741a34150419031403184a0a490a940917484938193a98397839173a073807387a175a154a19871a471a371437197317031)) = box27686_11_gram571_run0 := by decide +kernel

private def box27686_11_gram571_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram571_run0.bind (run row27686Orientation.signs 5 0xa08780a47094a0849783))).map Grid.toRows)
private def box27686_11_gram571_run32 : Option (Grid 12) := box27686_11_gram571_run32Rows.map Grid.ofRows
private theorem box27686_11_gram571_run32_eq : (box27686_11_gram571_run0.bind (run row27686Orientation.signs 5 0xa08780a47094a0849783)) = box27686_11_gram571_run32 := by decide +kernel

private theorem box27686_11_gram571_run : box27686_11_gram570_left.bind (run row27686Orientation.signs 37 0xa08780a47094a0849783a073807387a184a1a091809170518741a34150419031403184a0a490a940917484938193a98397839173a073807387a175a154a19871a471a371437197317031) = box27686_11_gram571_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa08780a47094a0849783a073807387a184a1a091809170518741a34150419031403184a0a490a940917484938193a98397839173a073807387a175a154a19871a471a371437197317031 box27686_11_gram571_run0_eq (box27686_11_gram571_run32_eq)

def box27686_11_gram571 : Tree 12 := .close 37 0xa08780a47094a0849783a073807387a184a1a091809170518741a34150419031403184a0a490a940917484938193a98397839173a073807387a175a154a19871a471a371437197317031
private theorem box27686_11_gram571_checked : box27686_11_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram570_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram571_run (by decide +kernel)

private def box27686_11_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram570_right.bind (run row27686Orientation.signs 32 0x409898b696a5a974957497839573807387a196a18471874197319031a6218621984096b886a561a5a685a974917497838573a273827381732173a6539843635287a184a1857154715371874132706320321084a78493a983527381732173607287a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_11_gram572_run0 : Option (Grid 12) := box27686_11_gram572_run0Rows.map Grid.ofRows
private theorem box27686_11_gram572_run0_eq : (box27686_11_gram570_right.bind (run row27686Orientation.signs 32 0x409898b696a5a974957497839573807387a196a18471874197319031a6218621984096b886a561a5a685a974917497838573a273827381732173a6539843635287a184a1857154715371874132706320321084a78493a983527381732173607287a175a1a471a371537143717031)) = box27686_11_gram572_run0 := by decide +kernel

private def box27686_11_gram572_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram572_run0.bind (run row27686Orientation.signs 23 0x409898b696a5a974957497839573807387a196a18471874197319031a6218621984096b886a561a5a685a9749174))).map Grid.toRows)
private def box27686_11_gram572_run32 : Option (Grid 12) := box27686_11_gram572_run32Rows.map Grid.ofRows
private theorem box27686_11_gram572_run32_eq : (box27686_11_gram572_run0.bind (run row27686Orientation.signs 23 0x409898b696a5a974957497839573807387a196a18471874197319031a6218621984096b886a561a5a685a9749174)) = box27686_11_gram572_run32 := by decide +kernel

private theorem box27686_11_gram572_run : box27686_11_gram570_right.bind (run row27686Orientation.signs 55 0x409898b696a5a974957497839573807387a196a18471874197319031a6218621984096b886a561a5a685a974917497838573a273827381732173a6539843635287a184a1857154715371874132706320321084a78493a983527381732173607287a175a1a471a371537143717031) = box27686_11_gram572_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x409898b696a5a974957497839573807387a196a18471874197319031a6218621984096b886a561a5a685a974917497838573a273827381732173a6539843635287a184a1857154715371874132706320321084a78493a983527381732173607287a175a1a471a371537143717031 box27686_11_gram572_run0_eq (box27686_11_gram572_run32_eq)

def box27686_11_gram572 : Tree 12 := .close 55 0x409898b696a5a974957497839573807387a196a18471874197319031a6218621984096b886a561a5a685a974917497838573a273827381732173a6539843635287a184a1857154715371874132706320321084a78493a983527381732173607287a175a1a471a371537143717031
private theorem box27686_11_gram572_checked : box27686_11_gram572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram570_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram572_run (by decide +kernel)

def box27686_11_gram570 : Tree 12 := .split 11 0x917497839173817398109174978387a1817387a175a1 1 7 (-54488759318378) box27686_11_gram571 box27686_11_gram572
private theorem box27686_11_gram570_checked : box27686_11_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram568_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram570_run box27686_11_gram570_left_eq box27686_11_gram570_right_eq box27686_11_gram571_checked box27686_11_gram572_checked

def box27686_11_gram568 : Tree 12 := .split 9 0x984084934031327098408473807343717031 1 10 (101108986783525) box27686_11_gram569 box27686_11_gram570
private theorem box27686_11_gram568_checked : box27686_11_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram564_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram568_run box27686_11_gram568_left_eq box27686_11_gram568_right_eq box27686_11_gram569_checked box27686_11_gram570_checked

def box27686_11_gram564 : Tree 12 := .split 6 0x87a143a787a375a1a471a371 3 7 (49902999851959) box27686_11_gram565 box27686_11_gram568
private theorem box27686_11_gram564_checked : box27686_11_gram564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram562_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram564_run box27686_11_gram564_left_eq box27686_11_gram564_right_eq box27686_11_gram565_checked box27686_11_gram568_checked

def box27686_11_gram562 : Tree 12 := .split 2 0x84717031 1 10 (89453929917238) box27686_11_gram563 box27686_11_gram564
private theorem box27686_11_gram562_checked : box27686_11_gram562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram561_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram562_run box27686_11_gram562_left_eq box27686_11_gram562_right_eq box27686_11_gram563_checked box27686_11_gram564_checked

private def box27686_11_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram561_right.bind (run row27686Orientation.signs 14 0x21303210217363722130321021737653637221303210217332102173))).map Grid.toRows)
private def box27686_11_gram573_run0 : Option (Grid 12) := box27686_11_gram573_run0Rows.map Grid.ofRows
private theorem box27686_11_gram573_run0_eq : (box27686_11_gram561_right.bind (run row27686Orientation.signs 14 0x21303210217363722130321021737653637221303210217332102173)) = box27686_11_gram573_run0 := by decide +kernel

private theorem box27686_11_gram573_run : box27686_11_gram561_right.bind (run row27686Orientation.signs 14 0x21303210217363722130321021737653637221303210217332102173) = box27686_11_gram573_run0 :=
  box27686_11_gram573_run0_eq

private def box27686_11_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram573_run0 0 0 1 10 (89453929917238) false).map Grid.toRows)
private def box27686_11_gram573_left : Option (Grid 12) := box27686_11_gram573_leftRows.map Grid.ofRows
private theorem box27686_11_gram573_left_eq : splitChild? row27686Orientation.signs box27686_11_gram573_run0 0 0 1 10 (89453929917238) false = box27686_11_gram573_left := by decide +kernel

private def box27686_11_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram573_run0 0 0 1 10 (89453929917238) true).map Grid.toRows)
private def box27686_11_gram573_right : Option (Grid 12) := box27686_11_gram573_rightRows.map Grid.ofRows
private theorem box27686_11_gram573_right_eq : splitChild? row27686Orientation.signs box27686_11_gram573_run0 0 0 1 10 (89453929917238) true = box27686_11_gram573_right := by decide +kernel

private def box27686_11_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram573_left.bind (run row27686Orientation.signs 10 0x765387a1817387a1817387a15371817387a175a1))).map Grid.toRows)
private def box27686_11_gram574_run0 : Option (Grid 12) := box27686_11_gram574_run0Rows.map Grid.ofRows
private theorem box27686_11_gram574_run0_eq : (box27686_11_gram573_left.bind (run row27686Orientation.signs 10 0x765387a1817387a1817387a15371817387a175a1)) = box27686_11_gram574_run0 := by decide +kernel

private theorem box27686_11_gram574_run : box27686_11_gram573_left.bind (run row27686Orientation.signs 10 0x765387a1817387a1817387a15371817387a175a1) = box27686_11_gram574_run0 :=
  box27686_11_gram574_run0_eq

private def box27686_11_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram574_run0 0 0 3 7 (49902999851959) false).map Grid.toRows)
private def box27686_11_gram574_left : Option (Grid 12) := box27686_11_gram574_leftRows.map Grid.ofRows
private theorem box27686_11_gram574_left_eq : splitChild? row27686Orientation.signs box27686_11_gram574_run0 0 0 3 7 (49902999851959) false = box27686_11_gram574_left := by decide +kernel

private def box27686_11_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram574_run0 0 0 3 7 (49902999851959) true).map Grid.toRows)
private def box27686_11_gram574_right : Option (Grid 12) := box27686_11_gram574_rightRows.map Grid.ofRows
private theorem box27686_11_gram574_right_eq : splitChild? row27686Orientation.signs box27686_11_gram574_run0 0 0 3 7 (49902999851959) true = box27686_11_gram574_right := by decide +kernel

private def box27686_11_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram574_left.bind (run row27686Orientation.signs 32 0x31202186617582736182763287a1867176212130321063a861a5a6858573827381737653618287a1a62186212130321061a5a273827381732173a653635287a121303210527381732173a3715371))).map Grid.toRows)
private def box27686_11_gram575_run0 : Option (Grid 12) := box27686_11_gram575_run0Rows.map Grid.ofRows
private theorem box27686_11_gram575_run0_eq : (box27686_11_gram574_left.bind (run row27686Orientation.signs 32 0x31202186617582736182763287a1867176212130321063a861a5a6858573827381737653618287a1a62186212130321061a5a273827381732173a653635287a121303210527381732173a3715371)) = box27686_11_gram575_run0 := by decide +kernel

private def box27686_11_gram575_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram575_run0.bind (run row27686Orientation.signs 7 0x31202186617582736182763287a1))).map Grid.toRows)
private def box27686_11_gram575_run32 : Option (Grid 12) := box27686_11_gram575_run32Rows.map Grid.ofRows
private theorem box27686_11_gram575_run32_eq : (box27686_11_gram575_run0.bind (run row27686Orientation.signs 7 0x31202186617582736182763287a1)) = box27686_11_gram575_run32 := by decide +kernel

private theorem box27686_11_gram575_run : box27686_11_gram574_left.bind (run row27686Orientation.signs 39 0x31202186617582736182763287a1867176212130321063a861a5a6858573827381737653618287a1a62186212130321061a5a273827381732173a653635287a121303210527381732173a3715371) = box27686_11_gram575_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x31202186617582736182763287a1867176212130321063a861a5a6858573827381737653618287a1a62186212130321061a5a273827381732173a653635287a121303210527381732173a3715371 box27686_11_gram575_run0_eq (box27686_11_gram575_run32_eq)

def box27686_11_gram575 : Tree 12 := .close 39 0x31202186617582736182763287a1867176212130321063a861a5a6858573827381737653618287a1a62186212130321061a5a273827381732173a653635287a121303210527381732173a3715371
private theorem box27686_11_gram575_checked : box27686_11_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram574_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram575_run (by decide +kernel)

private def box27686_11_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram574_right.bind (run row27686Orientation.signs 17 0x9830213086a58573527381738073a6536352703263203210527321736072a3717031))).map Grid.toRows)
private def box27686_11_gram576_run0 : Option (Grid 12) := box27686_11_gram576_run0Rows.map Grid.ofRows
private theorem box27686_11_gram576_run0_eq : (box27686_11_gram574_right.bind (run row27686Orientation.signs 17 0x9830213086a58573527381738073a6536352703263203210527321736072a3717031)) = box27686_11_gram576_run0 := by decide +kernel

private theorem box27686_11_gram576_run : box27686_11_gram574_right.bind (run row27686Orientation.signs 17 0x9830213086a58573527381738073a6536352703263203210527321736072a3717031) = box27686_11_gram576_run0 :=
  box27686_11_gram576_run0_eq

private def box27686_11_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram576_run0 0 0 1 7 (-31178645585804) false).map Grid.toRows)
private def box27686_11_gram576_left : Option (Grid 12) := box27686_11_gram576_leftRows.map Grid.ofRows
private theorem box27686_11_gram576_left_eq : splitChild? row27686Orientation.signs box27686_11_gram576_run0 0 0 1 7 (-31178645585804) false = box27686_11_gram576_left := by decide +kernel

private def box27686_11_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram576_run0 0 0 1 7 (-31178645585804) true).map Grid.toRows)
private def box27686_11_gram576_right : Option (Grid 12) := box27686_11_gram576_rightRows.map Grid.ofRows
private theorem box27686_11_gram576_right_eq : splitChild? row27686Orientation.signs box27686_11_gram576_run0 0 0 1 7 (-31178645585804) true = box27686_11_gram576_right := by decide +kernel

private def box27686_11_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram576_left.bind (run row27686Orientation.signs 32 0x71966175763296719731762161a996b863a861a5a685a974987491748493a98397838573a6537653635287a184a198718571537143719731862184a743a761a591749783827352738173a653635287a175a1a471a3715371))).map Grid.toRows)
private def box27686_11_gram577_run0 : Option (Grid 12) := box27686_11_gram577_run0Rows.map Grid.ofRows
private theorem box27686_11_gram577_run0_eq : (box27686_11_gram576_left.bind (run row27686Orientation.signs 32 0x71966175763296719731762161a996b863a861a5a685a974987491748493a98397838573a6537653635287a184a198718571537143719731862184a743a761a591749783827352738173a653635287a175a1a471a3715371)) = box27686_11_gram577_run0 := by decide +kernel

private def box27686_11_gram577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram577_run0.bind (run row27686Orientation.signs 12 0x71966175763296719731762161a996b863a861a5a685a974))).map Grid.toRows)
private def box27686_11_gram577_run32 : Option (Grid 12) := box27686_11_gram577_run32Rows.map Grid.ofRows
private theorem box27686_11_gram577_run32_eq : (box27686_11_gram577_run0.bind (run row27686Orientation.signs 12 0x71966175763296719731762161a996b863a861a5a685a974)) = box27686_11_gram577_run32 := by decide +kernel

private theorem box27686_11_gram577_run : box27686_11_gram576_left.bind (run row27686Orientation.signs 44 0x71966175763296719731762161a996b863a861a5a685a974987491748493a98397838573a6537653635287a184a198718571537143719731862184a743a761a591749783827352738173a653635287a175a1a471a3715371) = box27686_11_gram577_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x71966175763296719731762161a996b863a861a5a685a974987491748493a98397838573a6537653635287a184a198718571537143719731862184a743a761a591749783827352738173a653635287a175a1a471a3715371 box27686_11_gram577_run0_eq (box27686_11_gram577_run32_eq)

def box27686_11_gram577 : Tree 12 := .close 44 0x71966175763296719731762161a996b863a861a5a685a974987491748493a98397838573a6537653635287a184a198718571537143719731862184a743a761a591749783827352738173a653635287a175a1a471a3715371
private theorem box27686_11_gram577_checked : box27686_11_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram576_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram577_run (by decide +kernel)

private def box27686_11_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram576_right.bind (run row27686Orientation.signs 24 0x856286718261862176216187617585738273527387a176212130321061a581732173a6537653635287a175a1a3715371))).map Grid.toRows)
private def box27686_11_gram578_run0 : Option (Grid 12) := box27686_11_gram578_run0Rows.map Grid.ofRows
private theorem box27686_11_gram578_run0_eq : (box27686_11_gram576_right.bind (run row27686Orientation.signs 24 0x856286718261862176216187617585738273527387a176212130321061a581732173a6537653635287a175a1a3715371)) = box27686_11_gram578_run0 := by decide +kernel

private theorem box27686_11_gram578_run : box27686_11_gram576_right.bind (run row27686Orientation.signs 24 0x856286718261862176216187617585738273527387a176212130321061a581732173a6537653635287a175a1a3715371) = box27686_11_gram578_run0 :=
  box27686_11_gram578_run0_eq

def box27686_11_gram578 : Tree 12 := .close 24 0x856286718261862176216187617585738273527387a176212130321061a581732173a6537653635287a175a1a3715371
private theorem box27686_11_gram578_checked : box27686_11_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram576_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram578_run (by decide +kernel)

def box27686_11_gram576 : Tree 12 := .split 17 0x9830213086a58573527381738073a6536352703263203210527321736072a3717031 1 7 (-31178645585804) box27686_11_gram577 box27686_11_gram578
private theorem box27686_11_gram576_checked : box27686_11_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram574_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram576_run box27686_11_gram576_left_eq box27686_11_gram576_right_eq box27686_11_gram577_checked box27686_11_gram578_checked

def box27686_11_gram574 : Tree 12 := .split 10 0x765387a1817387a1817387a15371817387a175a1 3 7 (49902999851959) box27686_11_gram575 box27686_11_gram576
private theorem box27686_11_gram574_checked : box27686_11_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram573_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram574_run box27686_11_gram574_left_eq box27686_11_gram574_right_eq box27686_11_gram575_checked box27686_11_gram576_checked

private def box27686_11_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram573_right.bind (run row27686Orientation.signs 6 0x615287a15273537175a1a471))).map Grid.toRows)
private def box27686_11_gram579_run0 : Option (Grid 12) := box27686_11_gram579_run0Rows.map Grid.ofRows
private theorem box27686_11_gram579_run0_eq : (box27686_11_gram573_right.bind (run row27686Orientation.signs 6 0x615287a15273537175a1a471)) = box27686_11_gram579_run0 := by decide +kernel

private theorem box27686_11_gram579_run : box27686_11_gram573_right.bind (run row27686Orientation.signs 6 0x615287a15273537175a1a471) = box27686_11_gram579_run0 :=
  box27686_11_gram579_run0_eq

private def box27686_11_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram579_run0 0 0 3 7 (49902999851959) false).map Grid.toRows)
private def box27686_11_gram579_left : Option (Grid 12) := box27686_11_gram579_leftRows.map Grid.ofRows
private theorem box27686_11_gram579_left_eq : splitChild? row27686Orientation.signs box27686_11_gram579_run0 0 0 3 7 (49902999851959) false = box27686_11_gram579_left := by decide +kernel

private def box27686_11_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram579_run0 0 0 3 7 (49902999851959) true).map Grid.toRows)
private def box27686_11_gram579_right : Option (Grid 12) := box27686_11_gram579_rightRows.map Grid.ofRows
private theorem box27686_11_gram579_right_eq : splitChild? row27686Orientation.signs box27686_11_gram579_run0 0 0 3 7 (49902999851959) true = box27686_11_gram579_right := by decide +kernel

private def box27686_11_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram579_left.bind (run row27686Orientation.signs 32 0x632161302130321063b860a8b3a6ba86218661a582738173a0738073a382637260728732703287a1a68176818261a6218621a02163a861a5a27382738173a382873287a186718261a621862176212130321061a58173a07387a1a6212130321061a5a273827381732173a6212130321061a5a2732173a6536352a37153717031))).map Grid.toRows)
private def box27686_11_gram580_run0 : Option (Grid 12) := box27686_11_gram580_run0Rows.map Grid.ofRows
private theorem box27686_11_gram580_run0_eq : (box27686_11_gram579_left.bind (run row27686Orientation.signs 32 0x632161302130321063b860a8b3a6ba86218661a582738173a0738073a382637260728732703287a1a68176818261a6218621a02163a861a5a27382738173a382873287a186718261a621862176212130321061a58173a07387a1a6212130321061a5a273827381732173a6212130321061a5a2732173a6536352a37153717031)) = box27686_11_gram580_run0 := by decide +kernel

private def box27686_11_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram580_run0.bind (run row27686Orientation.signs 32 0x632161302130321063b860a8b3a6ba86218661a582738173a0738073a382637260728732703287a1a68176818261a6218621a02163a861a5a27382738173a382))).map Grid.toRows)
private def box27686_11_gram580_run32 : Option (Grid 12) := box27686_11_gram580_run32Rows.map Grid.ofRows
private theorem box27686_11_gram580_run32_eq : (box27686_11_gram580_run0.bind (run row27686Orientation.signs 32 0x632161302130321063b860a8b3a6ba86218661a582738173a0738073a382637260728732703287a1a68176818261a6218621a02163a861a5a27382738173a382)) = box27686_11_gram580_run32 := by decide +kernel

private theorem box27686_11_gram580_run : box27686_11_gram579_left.bind (run row27686Orientation.signs 64 0x632161302130321063b860a8b3a6ba86218661a582738173a0738073a382637260728732703287a1a68176818261a6218621a02163a861a5a27382738173a382873287a186718261a621862176212130321061a58173a07387a1a6212130321061a5a273827381732173a6212130321061a5a2732173a6536352a37153717031) = box27686_11_gram580_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x632161302130321063b860a8b3a6ba86218661a582738173a0738073a382637260728732703287a1a68176818261a6218621a02163a861a5a27382738173a382873287a186718261a621862176212130321061a58173a07387a1a6212130321061a5a273827381732173a6212130321061a5a2732173a6536352a37153717031 box27686_11_gram580_run0_eq (box27686_11_gram580_run32_eq)

def box27686_11_gram580 : Tree 12 := .close 64 0x632161302130321063b860a8b3a6ba86218661a582738173a0738073a382637260728732703287a1a68176818261a6218621a02163a861a5a27382738173a382873287a186718261a621862176212130321061a58173a07387a1a6212130321061a5a273827381732173a6212130321061a5a2732173a6536352a37153717031
private theorem box27686_11_gram580_checked : box27686_11_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram579_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram580_run (by decide +kernel)

private def box27686_11_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram579_right.bind (run row27686Orientation.signs 32 0x61a58173807387a1a62161a5817387a1a62161a5a273817387a1a6212130321061a5817387a1a6212130321061a5a62161a5a2738173703287a1a62121303210a27340312130321043a78173217376538471a3714371))).map Grid.toRows)
private def box27686_11_gram581_run0 : Option (Grid 12) := box27686_11_gram581_run0Rows.map Grid.ofRows
private theorem box27686_11_gram581_run0_eq : (box27686_11_gram579_right.bind (run row27686Orientation.signs 32 0x61a58173807387a1a62161a5817387a1a62161a5a273817387a1a6212130321061a5817387a1a6212130321061a5a62161a5a2738173703287a1a62121303210a27340312130321043a78173217376538471a3714371)) = box27686_11_gram581_run0 := by decide +kernel

private def box27686_11_gram581_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram581_run0.bind (run row27686Orientation.signs 11 0x61a58173807387a1a62161a5817387a1a62161a5a273))).map Grid.toRows)
private def box27686_11_gram581_run32 : Option (Grid 12) := box27686_11_gram581_run32Rows.map Grid.ofRows
private theorem box27686_11_gram581_run32_eq : (box27686_11_gram581_run0.bind (run row27686Orientation.signs 11 0x61a58173807387a1a62161a5817387a1a62161a5a273)) = box27686_11_gram581_run32 := by decide +kernel

private theorem box27686_11_gram581_run : box27686_11_gram579_right.bind (run row27686Orientation.signs 43 0x61a58173807387a1a62161a5817387a1a62161a5a273817387a1a6212130321061a5817387a1a6212130321061a5a62161a5a2738173703287a1a62121303210a27340312130321043a78173217376538471a3714371) = box27686_11_gram581_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x61a58173807387a1a62161a5817387a1a62161a5a273817387a1a6212130321061a5817387a1a6212130321061a5a62161a5a2738173703287a1a62121303210a27340312130321043a78173217376538471a3714371 box27686_11_gram581_run0_eq (box27686_11_gram581_run32_eq)

private def box27686_11_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram581_run32 0 0 1 7 (-31178645585804) false).map Grid.toRows)
private def box27686_11_gram581_left : Option (Grid 12) := box27686_11_gram581_leftRows.map Grid.ofRows
private theorem box27686_11_gram581_left_eq : splitChild? row27686Orientation.signs box27686_11_gram581_run32 0 0 1 7 (-31178645585804) false = box27686_11_gram581_left := by decide +kernel

private def box27686_11_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram581_run32 0 0 1 7 (-31178645585804) true).map Grid.toRows)
private def box27686_11_gram581_right : Option (Grid 12) := box27686_11_gram581_rightRows.map Grid.ofRows
private theorem box27686_11_gram581_right_eq : splitChild? row27686Orientation.signs box27686_11_gram581_run32 0 0 1 7 (-31178645585804) true = box27686_11_gram581_right := by decide +kernel

private def box27686_11_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram581_left.bind (run row27686Orientation.signs 32 0x847184616490964096b861758493817360728732763287a184a1768160818671637182614031984063a884a743a764a5a6856175857382738173807387a175a1a6718671a47164715471a371537143717031762184909830))).map Grid.toRows)
private def box27686_11_gram582_run0 : Option (Grid 12) := box27686_11_gram582_run0Rows.map Grid.ofRows
private theorem box27686_11_gram582_run0_eq : (box27686_11_gram581_left.bind (run row27686Orientation.signs 32 0x847184616490964096b861758493817360728732763287a184a1768160818671637182614031984063a884a743a764a5a6856175857382738173807387a175a1a6718671a47164715471a371537143717031762184909830)) = box27686_11_gram582_run0 := by decide +kernel

private def box27686_11_gram582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram582_run0.bind (run row27686Orientation.signs 12 0x847184616490964096b861758493817360728732763287a1))).map Grid.toRows)
private def box27686_11_gram582_run32 : Option (Grid 12) := box27686_11_gram582_run32Rows.map Grid.ofRows
private theorem box27686_11_gram582_run32_eq : (box27686_11_gram582_run0.bind (run row27686Orientation.signs 12 0x847184616490964096b861758493817360728732763287a1)) = box27686_11_gram582_run32 := by decide +kernel

private theorem box27686_11_gram582_run : box27686_11_gram581_left.bind (run row27686Orientation.signs 44 0x847184616490964096b861758493817360728732763287a184a1768160818671637182614031984063a884a743a764a5a6856175857382738173807387a175a1a6718671a47164715471a371537143717031762184909830) = box27686_11_gram582_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x847184616490964096b861758493817360728732763287a184a1768160818671637182614031984063a884a743a764a5a6856175857382738173807387a175a1a6718671a47164715471a371537143717031762184909830 box27686_11_gram582_run0_eq (box27686_11_gram582_run32_eq)

def box27686_11_gram582 : Tree 12 := .close 44 0x847184616490964096b861758493817360728732763287a184a1768160818671637182614031984063a884a743a764a5a6856175857382738173807387a175a1a6718671a47164715471a371537143717031762184909830
private theorem box27686_11_gram582_checked : box27686_11_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram581_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram582_run (by decide +kernel)

private def box27686_11_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram581_right.bind (run row27686Orientation.signs 27 0x8176617575a38173a3828732763287a1826163212130321063a8a68561758573a27382738173217387a175a1a6718671a37153717621))).map Grid.toRows)
private def box27686_11_gram583_run0 : Option (Grid 12) := box27686_11_gram583_run0Rows.map Grid.ofRows
private theorem box27686_11_gram583_run0_eq : (box27686_11_gram581_right.bind (run row27686Orientation.signs 27 0x8176617575a38173a3828732763287a1826163212130321063a8a68561758573a27382738173217387a175a1a6718671a37153717621)) = box27686_11_gram583_run0 := by decide +kernel

private theorem box27686_11_gram583_run : box27686_11_gram581_right.bind (run row27686Orientation.signs 27 0x8176617575a38173a3828732763287a1826163212130321063a8a68561758573a27382738173217387a175a1a6718671a37153717621) = box27686_11_gram583_run0 :=
  box27686_11_gram583_run0_eq

def box27686_11_gram583 : Tree 12 := .close 27 0x8176617575a38173a3828732763287a1826163212130321063a8a68561758573a27382738173217387a175a1a6718671a37153717621
private theorem box27686_11_gram583_checked : box27686_11_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram581_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram583_run (by decide +kernel)

def box27686_11_gram581 : Tree 12 := .split 43 0x61a58173807387a1a62161a5817387a1a62161a5a273817387a1a6212130321061a5817387a1a6212130321061a5a62161a5a2738173703287a1a62121303210a27340312130321043a78173217376538471a3714371 1 7 (-31178645585804) box27686_11_gram582 box27686_11_gram583
private theorem box27686_11_gram581_checked : box27686_11_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram579_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram581_run box27686_11_gram581_left_eq box27686_11_gram581_right_eq box27686_11_gram582_checked box27686_11_gram583_checked

def box27686_11_gram579 : Tree 12 := .split 6 0x615287a15273537175a1a471 3 7 (49902999851959) box27686_11_gram580 box27686_11_gram581
private theorem box27686_11_gram579_checked : box27686_11_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram573_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram579_run box27686_11_gram579_left_eq box27686_11_gram579_right_eq box27686_11_gram580_checked box27686_11_gram581_checked

def box27686_11_gram573 : Tree 12 := .split 14 0x21303210217363722130321021737653637221303210217332102173 1 10 (89453929917238) box27686_11_gram574 box27686_11_gram579
private theorem box27686_11_gram573_checked : box27686_11_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram561_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram573_run box27686_11_gram573_left_eq box27686_11_gram573_right_eq box27686_11_gram574_checked box27686_11_gram579_checked

def box27686_11_gram561 : Tree 12 := .split 0 0x0 1 7 (-42833702452091) box27686_11_gram562 box27686_11_gram573
theorem box27686_11_gram561_checked : box27686_11_gram561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram549_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram561_run box27686_11_gram561_left_eq box27686_11_gram561_right_eq box27686_11_gram562_checked box27686_11_gram573_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
