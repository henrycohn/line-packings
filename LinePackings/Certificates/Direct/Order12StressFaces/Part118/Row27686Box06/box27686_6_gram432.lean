module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_6_gram432_run : box27686_6_gram431_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram431_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram431_left

private def box27686_6_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram431_left 0 0 3 7 (36010033564924) false).map Grid.toRows)
private def box27686_6_gram432_left : Option (Grid 12) := box27686_6_gram432_leftRows.map Grid.ofRows
private theorem box27686_6_gram432_left_eq : splitChild? row27686Orientation.signs box27686_6_gram431_left 0 0 3 7 (36010033564924) false = box27686_6_gram432_left := by decide +kernel

private def box27686_6_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram431_left 0 0 3 7 (36010033564924) true).map Grid.toRows)
private def box27686_6_gram432_right : Option (Grid 12) := box27686_6_gram432_rightRows.map Grid.ofRows
private theorem box27686_6_gram432_right_eq : splitChild? row27686Orientation.signs box27686_6_gram431_left 0 0 3 7 (36010033564924) true = box27686_6_gram432_right := by decide +kernel

private def box27686_6_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram432_left.bind (run row27686Orientation.signs 12 0x2130321081732173703287a1213032102173213032102173))).map Grid.toRows)
private def box27686_6_gram433_run0 : Option (Grid 12) := box27686_6_gram433_run0Rows.map Grid.ofRows
private theorem box27686_6_gram433_run0_eq : (box27686_6_gram432_left.bind (run row27686Orientation.signs 12 0x2130321081732173703287a1213032102173213032102173)) = box27686_6_gram433_run0 := by decide +kernel

private theorem box27686_6_gram433_run : box27686_6_gram432_left.bind (run row27686Orientation.signs 12 0x2130321081732173703287a1213032102173213032102173) = box27686_6_gram433_run0 :=
  box27686_6_gram433_run0_eq

private def box27686_6_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram433_run0 0 0 1 10 (40359845613659) false).map Grid.toRows)
private def box27686_6_gram433_left : Option (Grid 12) := box27686_6_gram433_leftRows.map Grid.ofRows
private theorem box27686_6_gram433_left_eq : splitChild? row27686Orientation.signs box27686_6_gram433_run0 0 0 1 10 (40359845613659) false = box27686_6_gram433_left := by decide +kernel

private def box27686_6_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram433_run0 0 0 1 10 (40359845613659) true).map Grid.toRows)
private def box27686_6_gram433_right : Option (Grid 12) := box27686_6_gram433_rightRows.map Grid.ofRows
private theorem box27686_6_gram433_right_eq : splitChild? row27686Orientation.signs box27686_6_gram433_run0 0 0 1 10 (40359845613659) true = box27686_6_gram433_right := by decide +kernel

private def box27686_6_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram433_left.bind (run row27686Orientation.signs 32 0x82b6b27686736372763287a1b78182712130321063877194b184b1939783867381732173637276327132632184909180213098103210b794719491749783217380736182713270327031862191809840213032106187718482732173807376538672637287a184a1a4817081849098402130321084a782738173217380737653637287a175a1a471847121303210))).map Grid.toRows)
private def box27686_6_gram434_run0 : Option (Grid 12) := box27686_6_gram434_run0Rows.map Grid.ofRows
private theorem box27686_6_gram434_run0_eq : (box27686_6_gram433_left.bind (run row27686Orientation.signs 32 0x82b6b27686736372763287a1b78182712130321063877194b184b1939783867381732173637276327132632184909180213098103210b794719491749783217380736182713270327031862191809840213032106187718482732173807376538672637287a184a1a4817081849098402130321084a782738173217380737653637287a175a1a471847121303210)) = box27686_6_gram434_run0 := by decide +kernel

private def box27686_6_gram434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram434_run0.bind (run row27686Orientation.signs 32 0x82b6b27686736372763287a1b78182712130321063877194b184b1939783867381732173637276327132632184909180213098103210b79471949174978321738073618271327032703186219180))).map Grid.toRows)
private def box27686_6_gram434_run32 : Option (Grid 12) := box27686_6_gram434_run32Rows.map Grid.ofRows
private theorem box27686_6_gram434_run32_eq : (box27686_6_gram434_run0.bind (run row27686Orientation.signs 32 0x82b6b27686736372763287a1b78182712130321063877194b184b1939783867381732173637276327132632184909180213098103210b79471949174978321738073618271327032703186219180)) = box27686_6_gram434_run32 := by decide +kernel

private def box27686_6_gram434_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram434_run32.bind (run row27686Orientation.signs 7 0x82b6b27686736372763287a1b781))).map Grid.toRows)
private def box27686_6_gram434_run64 : Option (Grid 12) := box27686_6_gram434_run64Rows.map Grid.ofRows
private theorem box27686_6_gram434_run64_eq : (box27686_6_gram434_run32.bind (run row27686Orientation.signs 7 0x82b6b27686736372763287a1b781)) = box27686_6_gram434_run64 := by decide +kernel

private theorem box27686_6_gram434_run : box27686_6_gram433_left.bind (run row27686Orientation.signs 71 0x82b6b27686736372763287a1b78182712130321063877194b184b1939783867381732173637276327132632184909180213098103210b794719491749783217380736182713270327031862191809840213032106187718482732173807376538672637287a184a1a4817081849098402130321084a782738173217380737653637287a175a1a471847121303210) = box27686_6_gram434_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x82b6b27686736372763287a1b78182712130321063877194b184b1939783867381732173637276327132632184909180213098103210b794719491749783217380736182713270327031862191809840213032106187718482732173807376538672637287a184a1a4817081849098402130321084a782738173217380737653637287a175a1a471847121303210 box27686_6_gram434_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x82b6b27686736372763287a1b78182712130321063877194b184b1939783867381732173637276327132632184909180213098103210b79471949174978321738073618271327032703186219180 box27686_6_gram434_run32_eq (box27686_6_gram434_run64_eq))

def box27686_6_gram434 : Tree 12 := .close 71 0x82b6b27686736372763287a1b78182712130321063877194b184b1939783867381732173637276327132632184909180213098103210b794719491749783217380736182713270327031862191809840213032106187718482732173807376538672637287a184a1a4817081849098402130321084a782738173217380737653637287a175a1a471847121303210
private theorem box27686_6_gram434_checked : box27686_6_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram433_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram434_run (by decide +kernel)

private def box27686_6_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram433_right.bind (run row27686Orientation.signs 16 0x917497838273713287a1918098302130321081732173807387a1213032102173))).map Grid.toRows)
private def box27686_6_gram435_run0 : Option (Grid 12) := box27686_6_gram435_run0Rows.map Grid.ofRows
private theorem box27686_6_gram435_run0_eq : (box27686_6_gram433_right.bind (run row27686Orientation.signs 16 0x917497838273713287a1918098302130321081732173807387a1213032102173)) = box27686_6_gram435_run0 := by decide +kernel

private theorem box27686_6_gram435_run : box27686_6_gram433_right.bind (run row27686Orientation.signs 16 0x917497838273713287a1918098302130321081732173807387a1213032102173) = box27686_6_gram435_run0 :=
  box27686_6_gram435_run0_eq

private def box27686_6_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram435_run0 0 0 1 7 (-41138825006615) false).map Grid.toRows)
private def box27686_6_gram435_left : Option (Grid 12) := box27686_6_gram435_leftRows.map Grid.ofRows
private theorem box27686_6_gram435_left_eq : splitChild? row27686Orientation.signs box27686_6_gram435_run0 0 0 1 7 (-41138825006615) false = box27686_6_gram435_left := by decide +kernel

private def box27686_6_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram435_run0 0 0 1 7 (-41138825006615) true).map Grid.toRows)
private def box27686_6_gram435_right : Option (Grid 12) := box27686_6_gram435_rightRows.map Grid.ofRows
private theorem box27686_6_gram435_right_eq : splitChild? row27686Orientation.signs box27686_6_gram435_run0 0 0 1 7 (-41138825006615) true = box27686_6_gram435_right := by decide +kernel

private def box27686_6_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram435_left.bind (run row27686Orientation.signs 11 0x9871973181909180719491749783807387a198719741))).map Grid.toRows)
private def box27686_6_gram436_run0 : Option (Grid 12) := box27686_6_gram436_run0Rows.map Grid.ofRows
private theorem box27686_6_gram436_run0_eq : (box27686_6_gram435_left.bind (run row27686Orientation.signs 11 0x9871973181909180719491749783807387a198719741)) = box27686_6_gram436_run0 := by decide +kernel

private theorem box27686_6_gram436_run : box27686_6_gram435_left.bind (run row27686Orientation.signs 11 0x9871973181909180719491749783807387a198719741) = box27686_6_gram436_run0 :=
  box27686_6_gram436_run0_eq

def box27686_6_gram436 : Tree 12 := .close 11 0x9871973181909180719491749783807387a198719741
private theorem box27686_6_gram436_checked : box27686_6_gram436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram435_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram436_run (by decide +kernel)

private def box27686_6_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram435_right.bind (run row27686Orientation.signs 10 0x21655273618253718271213032108173217375a1))).map Grid.toRows)
private def box27686_6_gram437_run0 : Option (Grid 12) := box27686_6_gram437_run0Rows.map Grid.ofRows
private theorem box27686_6_gram437_run0_eq : (box27686_6_gram435_right.bind (run row27686Orientation.signs 10 0x21655273618253718271213032108173217375a1)) = box27686_6_gram437_run0 := by decide +kernel

private theorem box27686_6_gram437_run : box27686_6_gram435_right.bind (run row27686Orientation.signs 10 0x21655273618253718271213032108173217375a1) = box27686_6_gram437_run0 :=
  box27686_6_gram437_run0_eq

def box27686_6_gram437 : Tree 12 := .close 10 0x21655273618253718271213032108173217375a1
private theorem box27686_6_gram437_checked : box27686_6_gram437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram435_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram437_run (by decide +kernel)

def box27686_6_gram435 : Tree 12 := .split 16 0x917497838273713287a1918098302130321081732173807387a1213032102173 1 7 (-41138825006615) box27686_6_gram436 box27686_6_gram437
private theorem box27686_6_gram435_checked : box27686_6_gram435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram433_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram435_run box27686_6_gram435_left_eq box27686_6_gram435_right_eq box27686_6_gram436_checked box27686_6_gram437_checked

def box27686_6_gram433 : Tree 12 := .split 12 0x2130321081732173703287a1213032102173213032102173 1 10 (40359845613659) box27686_6_gram434 box27686_6_gram435
private theorem box27686_6_gram433_checked : box27686_6_gram433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram432_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram433_run box27686_6_gram433_left_eq box27686_6_gram433_right_eq box27686_6_gram434_checked box27686_6_gram435_checked

private def box27686_6_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram432_right.bind (run row27686Orientation.signs 9 0x817321738073703287a13210217321303270))).map Grid.toRows)
private def box27686_6_gram438_run0 : Option (Grid 12) := box27686_6_gram438_run0Rows.map Grid.ofRows
private theorem box27686_6_gram438_run0_eq : (box27686_6_gram432_right.bind (run row27686Orientation.signs 9 0x817321738073703287a13210217321303270)) = box27686_6_gram438_run0 := by decide +kernel

private theorem box27686_6_gram438_run : box27686_6_gram432_right.bind (run row27686Orientation.signs 9 0x817321738073703287a13210217321303270) = box27686_6_gram438_run0 :=
  box27686_6_gram438_run0_eq

private def box27686_6_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram438_run0 0 0 1 7 (-40359845613659) false).map Grid.toRows)
private def box27686_6_gram438_left : Option (Grid 12) := box27686_6_gram438_leftRows.map Grid.ofRows
private theorem box27686_6_gram438_left_eq : splitChild? row27686Orientation.signs box27686_6_gram438_run0 0 0 1 7 (-40359845613659) false = box27686_6_gram438_left := by decide +kernel

private def box27686_6_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram438_run0 0 0 1 7 (-40359845613659) true).map Grid.toRows)
private def box27686_6_gram438_right : Option (Grid 12) := box27686_6_gram438_rightRows.map Grid.ofRows
private theorem box27686_6_gram438_right_eq : splitChild? row27686Orientation.signs box27686_6_gram438_run0 0 0 1 7 (-40359845613659) true = box27686_6_gram438_right := by decide +kernel

private def box27686_6_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram438_left.bind (run row27686Orientation.signs 27 0x87a18791973181909180981080947184917481749783807387a1408184718490981084a7917497838173807387a1a471847170319830))).map Grid.toRows)
private def box27686_6_gram439_run0 : Option (Grid 12) := box27686_6_gram439_run0Rows.map Grid.ofRows
private theorem box27686_6_gram439_run0_eq : (box27686_6_gram438_left.bind (run row27686Orientation.signs 27 0x87a18791973181909180981080947184917481749783807387a1408184718490981084a7917497838173807387a1a471847170319830)) = box27686_6_gram439_run0 := by decide +kernel

private theorem box27686_6_gram439_run : box27686_6_gram438_left.bind (run row27686Orientation.signs 27 0x87a18791973181909180981080947184917481749783807387a1408184718490981084a7917497838173807387a1a471847170319830) = box27686_6_gram439_run0 :=
  box27686_6_gram439_run0_eq

def box27686_6_gram439 : Tree 12 := .close 27 0x87a18791973181909180981080947184917481749783807387a1408184718490981084a7917497838173807387a1a471847170319830
private theorem box27686_6_gram439_checked : box27686_6_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram438_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram439_run (by decide +kernel)

private def box27686_6_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram438_right.bind (run row27686Orientation.signs 18 0x3210213032102130321021303210817321736372703287a1213032108173217321303210))).map Grid.toRows)
private def box27686_6_gram440_run0 : Option (Grid 12) := box27686_6_gram440_run0Rows.map Grid.ofRows
private theorem box27686_6_gram440_run0_eq : (box27686_6_gram438_right.bind (run row27686Orientation.signs 18 0x3210213032102130321021303210817321736372703287a1213032108173217321303210)) = box27686_6_gram440_run0 := by decide +kernel

private theorem box27686_6_gram440_run : box27686_6_gram438_right.bind (run row27686Orientation.signs 18 0x3210213032102130321021303210817321736372703287a1213032108173217321303210) = box27686_6_gram440_run0 :=
  box27686_6_gram440_run0_eq

private def box27686_6_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram440_run0 0 0 1 10 (40359845613659) false).map Grid.toRows)
private def box27686_6_gram440_left : Option (Grid 12) := box27686_6_gram440_leftRows.map Grid.ofRows
private theorem box27686_6_gram440_left_eq : splitChild? row27686Orientation.signs box27686_6_gram440_run0 0 0 1 10 (40359845613659) false = box27686_6_gram440_left := by decide +kernel

private def box27686_6_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram440_run0 0 0 1 10 (40359845613659) true).map Grid.toRows)
private def box27686_6_gram440_right : Option (Grid 12) := box27686_6_gram440_rightRows.map Grid.ofRows
private theorem box27686_6_gram440_right_eq : splitChild? row27686Orientation.signs box27686_6_gram440_run0 0 0 1 10 (40359845613659) true = box27686_6_gram440_right := by decide +kernel

private def box27686_6_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram440_left.bind (run row27686Orientation.signs 32 0x82b6b27686737632b7816387b184867363727632637184909874b7839783b1836182867284a1408184909830b3a884a7618782738073765387a175a1a471a371))).map Grid.toRows)
private def box27686_6_gram441_run0 : Option (Grid 12) := box27686_6_gram441_run0Rows.map Grid.ofRows
private theorem box27686_6_gram441_run0_eq : (box27686_6_gram440_left.bind (run row27686Orientation.signs 32 0x82b6b27686737632b7816387b184867363727632637184909874b7839783b1836182867284a1408184909830b3a884a7618782738073765387a175a1a471a371)) = box27686_6_gram441_run0 := by decide +kernel

private theorem box27686_6_gram441_run : box27686_6_gram440_left.bind (run row27686Orientation.signs 32 0x82b6b27686737632b7816387b184867363727632637184909874b7839783b1836182867284a1408184909830b3a884a7618782738073765387a175a1a471a371) = box27686_6_gram441_run0 :=
  box27686_6_gram441_run0_eq

def box27686_6_gram441 : Tree 12 := .close 32 0x82b6b27686737632b7816387b184867363727632637184909874b7839783b1836182867284a1408184909830b3a884a7618782738073765387a175a1a471a371
private theorem box27686_6_gram441_checked : box27686_6_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram440_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram441_run (by decide +kernel)

private def box27686_6_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram440_right.bind (run row27686Orientation.signs 13 0x86726372765363727653637285a1857153718273765387a175a1))).map Grid.toRows)
private def box27686_6_gram442_run0 : Option (Grid 12) := box27686_6_gram442_run0Rows.map Grid.ofRows
private theorem box27686_6_gram442_run0_eq : (box27686_6_gram440_right.bind (run row27686Orientation.signs 13 0x86726372765363727653637285a1857153718273765387a175a1)) = box27686_6_gram442_run0 := by decide +kernel

private theorem box27686_6_gram442_run : box27686_6_gram440_right.bind (run row27686Orientation.signs 13 0x86726372765363727653637285a1857153718273765387a175a1) = box27686_6_gram442_run0 :=
  box27686_6_gram442_run0_eq

private def box27686_6_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram442_run0 0 0 3 7 (48086524654056) false).map Grid.toRows)
private def box27686_6_gram442_left : Option (Grid 12) := box27686_6_gram442_leftRows.map Grid.ofRows
private theorem box27686_6_gram442_left_eq : splitChild? row27686Orientation.signs box27686_6_gram442_run0 0 0 3 7 (48086524654056) false = box27686_6_gram442_left := by decide +kernel

private def box27686_6_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram442_run0 0 0 3 7 (48086524654056) true).map Grid.toRows)
private def box27686_6_gram442_right : Option (Grid 12) := box27686_6_gram442_rightRows.map Grid.ofRows
private theorem box27686_6_gram442_right_eq : splitChild? row27686Orientation.signs box27686_6_gram442_run0 0 0 3 7 (48086524654056) true = box27686_6_gram442_right := by decide +kernel

private def box27686_6_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram442_left.bind (run row27686Orientation.signs 32 0x8265867382735273526385626352862176215321321063a85286a685857382735273a653765361826352615287a185a18621213061203210827352738173217360727032a37153717031))).map Grid.toRows)
private def box27686_6_gram443_run0 : Option (Grid 12) := box27686_6_gram443_run0Rows.map Grid.ofRows
private theorem box27686_6_gram443_run0_eq : (box27686_6_gram442_left.bind (run row27686Orientation.signs 32 0x8265867382735273526385626352862176215321321063a85286a685857382735273a653765361826352615287a185a18621213061203210827352738173217360727032a37153717031)) = box27686_6_gram443_run0 := by decide +kernel

private def box27686_6_gram443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram443_run0.bind (run row27686Orientation.signs 5 0x82658673827352735263))).map Grid.toRows)
private def box27686_6_gram443_run32 : Option (Grid 12) := box27686_6_gram443_run32Rows.map Grid.ofRows
private theorem box27686_6_gram443_run32_eq : (box27686_6_gram443_run0.bind (run row27686Orientation.signs 5 0x82658673827352735263)) = box27686_6_gram443_run32 := by decide +kernel

private theorem box27686_6_gram443_run : box27686_6_gram442_left.bind (run row27686Orientation.signs 37 0x8265867382735273526385626352862176215321321063a85286a685857382735273a653765361826352615287a185a18621213061203210827352738173217360727032a37153717031) = box27686_6_gram443_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x8265867382735273526385626352862176215321321063a85286a685857382735273a653765361826352615287a185a18621213061203210827352738173217360727032a37153717031 box27686_6_gram443_run0_eq (box27686_6_gram443_run32_eq)

def box27686_6_gram443 : Tree 12 := .close 37 0x8265867382735273526385626352862176215321321063a85286a685857382735273a653765361826352615287a185a18621213061203210827352738173217360727032a37153717031
private theorem box27686_6_gram443_checked : box27686_6_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram442_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram443_run (by decide +kernel)

private def box27686_6_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram442_right.bind (run row27686Orientation.signs 21 0x21535362638752868673763263716182867287a12130321061a5a6858573827352738173217376535371))).map Grid.toRows)
private def box27686_6_gram444_run0 : Option (Grid 12) := box27686_6_gram444_run0Rows.map Grid.ofRows
private theorem box27686_6_gram444_run0_eq : (box27686_6_gram442_right.bind (run row27686Orientation.signs 21 0x21535362638752868673763263716182867287a12130321061a5a6858573827352738173217376535371)) = box27686_6_gram444_run0 := by decide +kernel

private theorem box27686_6_gram444_run : box27686_6_gram442_right.bind (run row27686Orientation.signs 21 0x21535362638752868673763263716182867287a12130321061a5a6858573827352738173217376535371) = box27686_6_gram444_run0 :=
  box27686_6_gram444_run0_eq

def box27686_6_gram444 : Tree 12 := .close 21 0x21535362638752868673763263716182867287a12130321061a5a6858573827352738173217376535371
private theorem box27686_6_gram444_checked : box27686_6_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram442_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram444_run (by decide +kernel)

def box27686_6_gram442 : Tree 12 := .split 13 0x86726372765363727653637285a1857153718273765387a175a1 3 7 (48086524654056) box27686_6_gram443 box27686_6_gram444
private theorem box27686_6_gram442_checked : box27686_6_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram440_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram442_run box27686_6_gram442_left_eq box27686_6_gram442_right_eq box27686_6_gram443_checked box27686_6_gram444_checked

def box27686_6_gram440 : Tree 12 := .split 18 0x3210213032102130321021303210817321736372703287a1213032108173217321303210 1 10 (40359845613659) box27686_6_gram441 box27686_6_gram442
private theorem box27686_6_gram440_checked : box27686_6_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram438_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram440_run box27686_6_gram440_left_eq box27686_6_gram440_right_eq box27686_6_gram441_checked box27686_6_gram442_checked

def box27686_6_gram438 : Tree 12 := .split 9 0x817321738073703287a13210217321303270 1 7 (-40359845613659) box27686_6_gram439 box27686_6_gram440
private theorem box27686_6_gram438_checked : box27686_6_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram432_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram438_run box27686_6_gram438_left_eq box27686_6_gram438_right_eq box27686_6_gram439_checked box27686_6_gram440_checked

def box27686_6_gram432 : Tree 12 := .split 0 0x0 3 7 (36010033564924) box27686_6_gram433 box27686_6_gram438
theorem box27686_6_gram432_checked : box27686_6_gram432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram431_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram432_run box27686_6_gram432_left_eq box27686_6_gram432_right_eq box27686_6_gram433_checked box27686_6_gram438_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
