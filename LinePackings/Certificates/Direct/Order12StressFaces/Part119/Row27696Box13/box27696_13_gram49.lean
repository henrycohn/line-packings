module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box13.Bounds

/-! # Gram checks for row 27696 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram35_right.bind (run row27696Orientation.signs 5 0x5296927675ba97b6b576))).map Grid.toRows)
private def box27696_13_gram49_run0 : Option (Grid 12) := box27696_13_gram49_run0Rows.map Grid.ofRows
private theorem box27696_13_gram49_run0_eq : (box27696_13_gram35_right.bind (run row27696Orientation.signs 5 0x5296927675ba97b6b576)) = box27696_13_gram49_run0 := by decide +kernel

private theorem box27696_13_gram49_run : box27696_13_gram35_right.bind (run row27696Orientation.signs 5 0x5296927675ba97b6b576) = box27696_13_gram49_run0 :=
  box27696_13_gram49_run0_eq

private def box27696_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram49_run0 0 0 7 11 (-98990800554032) false).map Grid.toRows)
private def box27696_13_gram49_left : Option (Grid 12) := box27696_13_gram49_leftRows.map Grid.ofRows
private theorem box27696_13_gram49_left_eq : splitChild? row27696Orientation.signs box27696_13_gram49_run0 0 0 7 11 (-98990800554032) false = box27696_13_gram49_left := by decide +kernel

private def box27696_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram49_run0 0 0 7 11 (-98990800554032) true).map Grid.toRows)
private def box27696_13_gram49_right : Option (Grid 12) := box27696_13_gram49_rightRows.map Grid.ofRows
private theorem box27696_13_gram49_right_eq : splitChild? row27696Orientation.signs box27696_13_gram49_run0 0 0 7 11 (-98990800554032) true = box27696_13_gram49_right := by decide +kernel

private def box27696_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram49_left.bind (run row27696Orientation.signs 29 0x32a9a287b1842130321082b784a7213082a9a4b7927642763276a395738561859875a475985385ba75baa3b8a8b754b742b7b39797b695b6b576))).map Grid.toRows)
private def box27696_13_gram50_run0 : Option (Grid 12) := box27696_13_gram50_run0Rows.map Grid.ofRows
private theorem box27696_13_gram50_run0_eq : (box27696_13_gram49_left.bind (run row27696Orientation.signs 29 0x32a9a287b1842130321082b784a7213082a9a4b7927642763276a395738561859875a475985385ba75baa3b8a8b754b742b7b39797b695b6b576)) = box27696_13_gram50_run0 := by decide +kernel

private theorem box27696_13_gram50_run : box27696_13_gram49_left.bind (run row27696Orientation.signs 29 0x32a9a287b1842130321082b784a7213082a9a4b7927642763276a395738561859875a475985385ba75baa3b8a8b754b742b7b39797b695b6b576) = box27696_13_gram50_run0 :=
  box27696_13_gram50_run0_eq

private def box27696_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram50_run0 0 0 6 7 (87443065216760) false).map Grid.toRows)
private def box27696_13_gram50_left : Option (Grid 12) := box27696_13_gram50_leftRows.map Grid.ofRows
private theorem box27696_13_gram50_left_eq : splitChild? row27696Orientation.signs box27696_13_gram50_run0 0 0 6 7 (87443065216760) false = box27696_13_gram50_left := by decide +kernel

private def box27696_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram50_run0 0 0 6 7 (87443065216760) true).map Grid.toRows)
private def box27696_13_gram50_right : Option (Grid 12) := box27696_13_gram50_rightRows.map Grid.ofRows
private theorem box27696_13_gram50_right_eq : splitChild? row27696Orientation.signs box27696_13_gram50_run0 0 0 6 7 (87443065216760) true = box27696_13_gram50_right := by decide +kernel

private def box27696_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram50_left.bind (run row27696Orientation.signs 32 0x735273513251523153212130532075ba32a9b5a7b576a9b275627162325152315031532150212130321032a9a287a39592a3a9b232512130321032a982b7a287a386b276927682765276a395a9b22130321032a9a6b786b7a28797b6b2969276827621303210))).map Grid.toRows)
private def box27696_13_gram51_run0 : Option (Grid 12) := box27696_13_gram51_run0Rows.map Grid.ofRows
private theorem box27696_13_gram51_run0_eq : (box27696_13_gram50_left.bind (run row27696Orientation.signs 32 0x735273513251523153212130532075ba32a9b5a7b576a9b275627162325152315031532150212130321032a9a287a39592a3a9b232512130321032a982b7a287a386b276927682765276a395a9b22130321032a9a6b786b7a28797b6b2969276827621303210)) = box27696_13_gram51_run0 := by decide +kernel

private def box27696_13_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram51_run0.bind (run row27696Orientation.signs 19 0x735273513251523153212130532075ba32a9b5a7b576a9b27562716232515231503153215021))).map Grid.toRows)
private def box27696_13_gram51_run32 : Option (Grid 12) := box27696_13_gram51_run32Rows.map Grid.ofRows
private theorem box27696_13_gram51_run32_eq : (box27696_13_gram51_run0.bind (run row27696Orientation.signs 19 0x735273513251523153212130532075ba32a9b5a7b576a9b27562716232515231503153215021)) = box27696_13_gram51_run32 := by decide +kernel

private theorem box27696_13_gram51_run : box27696_13_gram50_left.bind (run row27696Orientation.signs 51 0x735273513251523153212130532075ba32a9b5a7b576a9b275627162325152315031532150212130321032a9a287a39592a3a9b232512130321032a982b7a287a386b276927682765276a395a9b22130321032a9a6b786b7a28797b6b2969276827621303210) = box27696_13_gram51_run32 :=
  run_from_eq row27696Orientation.signs 32 19 0x735273513251523153212130532075ba32a9b5a7b576a9b275627162325152315031532150212130321032a9a287a39592a3a9b232512130321032a982b7a287a386b276927682765276a395a9b22130321032a9a6b786b7a28797b6b2969276827621303210 box27696_13_gram51_run0_eq (box27696_13_gram51_run32_eq)

def box27696_13_gram51 : Tree 12 := .close 51 0x735273513251523153212130532075ba32a9b5a7b576a9b275627162325152315031532150212130321032a9a287a39592a3a9b232512130321032a982b7a287a386b276927682765276a395a9b22130321032a9a6b786b7a28797b6b2969276827621303210
private theorem box27696_13_gram51_checked : box27696_13_gram51.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram50_left = true :=
  Tree.checkToFrom_close_eq box27696_13_gram51_run (by decide +kernel)

private def box27696_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram50_right.bind (run row27696Orientation.signs 32 0x9753736297327351325153212130321063a932a9a287a386927682765276a3957395a9b27162b2612130321075ba86b932a9a9b798b7a6b7a28797b695b6b57692768276b17661846472716221303210))).map Grid.toRows)
private def box27696_13_gram52_run0 : Option (Grid 12) := box27696_13_gram52_run0Rows.map Grid.ofRows
private theorem box27696_13_gram52_run0_eq : (box27696_13_gram50_right.bind (run row27696Orientation.signs 32 0x9753736297327351325153212130321063a932a9a287a386927682765276a3957395a9b27162b2612130321075ba86b932a9a9b798b7a6b7a28797b695b6b57692768276b17661846472716221303210)) = box27696_13_gram52_run0 := by decide +kernel

private def box27696_13_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram52_run0.bind (run row27696Orientation.signs 8 0x97537362973273513251532121303210))).map Grid.toRows)
private def box27696_13_gram52_run32 : Option (Grid 12) := box27696_13_gram52_run32Rows.map Grid.ofRows
private theorem box27696_13_gram52_run32_eq : (box27696_13_gram52_run0.bind (run row27696Orientation.signs 8 0x97537362973273513251532121303210)) = box27696_13_gram52_run32 := by decide +kernel

private theorem box27696_13_gram52_run : box27696_13_gram50_right.bind (run row27696Orientation.signs 40 0x9753736297327351325153212130321063a932a9a287a386927682765276a3957395a9b27162b2612130321075ba86b932a9a9b798b7a6b7a28797b695b6b57692768276b17661846472716221303210) = box27696_13_gram52_run32 :=
  run_from_eq row27696Orientation.signs 32 8 0x9753736297327351325153212130321063a932a9a287a386927682765276a3957395a9b27162b2612130321075ba86b932a9a9b798b7a6b7a28797b695b6b57692768276b17661846472716221303210 box27696_13_gram52_run0_eq (box27696_13_gram52_run32_eq)

def box27696_13_gram52 : Tree 12 := .close 40 0x9753736297327351325153212130321063a932a9a287a386927682765276a3957395a9b27162b2612130321075ba86b932a9a9b798b7a6b7a28797b695b6b57692768276b17661846472716221303210
private theorem box27696_13_gram52_checked : box27696_13_gram52.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box27696_13_gram52_run (by decide +kernel)

def box27696_13_gram50 : Tree 12 := .split 29 0x32a9a287b1842130321082b784a7213082a9a4b7927642763276a395738561859875a475985385ba75baa3b8a8b754b742b7b39797b695b6b576 6 7 (87443065216760) box27696_13_gram51 box27696_13_gram52
private theorem box27696_13_gram50_checked : box27696_13_gram50.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram49_left = true :=
  Tree.checkToFrom_split_eq box27696_13_gram50_run box27696_13_gram50_left_eq box27696_13_gram50_right_eq box27696_13_gram51_checked box27696_13_gram52_checked

private def box27696_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram49_right.bind (run row27696Orientation.signs 13 0x8261321021303210213032102130a38632767385618585baa8b7))).map Grid.toRows)
private def box27696_13_gram53_run0 : Option (Grid 12) := box27696_13_gram53_run0Rows.map Grid.ofRows
private theorem box27696_13_gram53_run0_eq : (box27696_13_gram49_right.bind (run row27696Orientation.signs 13 0x8261321021303210213032102130a38632767385618585baa8b7)) = box27696_13_gram53_run0 := by decide +kernel

private theorem box27696_13_gram53_run : box27696_13_gram49_right.bind (run row27696Orientation.signs 13 0x8261321021303210213032102130a38632767385618585baa8b7) = box27696_13_gram53_run0 :=
  box27696_13_gram53_run0_eq

private def box27696_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram53_run0 0 0 6 7 (87443065216760) false).map Grid.toRows)
private def box27696_13_gram53_left : Option (Grid 12) := box27696_13_gram53_leftRows.map Grid.ofRows
private theorem box27696_13_gram53_left_eq : splitChild? row27696Orientation.signs box27696_13_gram53_run0 0 0 6 7 (87443065216760) false = box27696_13_gram53_left := by decide +kernel

private def box27696_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram53_run0 0 0 6 7 (87443065216760) true).map Grid.toRows)
private def box27696_13_gram53_right : Option (Grid 12) := box27696_13_gram53_rightRows.map Grid.ofRows
private theorem box27696_13_gram53_right_eq : splitChild? row27696Orientation.signs box27696_13_gram53_run0 0 0 6 7 (87443065216760) true = box27696_13_gram53_right := by decide +kernel

private def box27696_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram53_left.bind (run row27696Orientation.signs 32 0x75ba32a995b6b576a395617571622130321075ba95b6b5762130321075ba32a9b576a3952130321075ba95b6b576a9b2213075baa287a3867186b5769276327675baa6b786b782b797b6b576b276))).map Grid.toRows)
private def box27696_13_gram54_run0 : Option (Grid 12) := box27696_13_gram54_run0Rows.map Grid.ofRows
private theorem box27696_13_gram54_run0_eq : (box27696_13_gram53_left.bind (run row27696Orientation.signs 32 0x75ba32a995b6b576a395617571622130321075ba95b6b5762130321075ba32a9b576a3952130321075ba95b6b576a9b2213075baa287a3867186b5769276327675baa6b786b782b797b6b576b276)) = box27696_13_gram54_run0 := by decide +kernel

private def box27696_13_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram54_run0.bind (run row27696Orientation.signs 7 0x75ba32a995b6b576a39561757162))).map Grid.toRows)
private def box27696_13_gram54_run32 : Option (Grid 12) := box27696_13_gram54_run32Rows.map Grid.ofRows
private theorem box27696_13_gram54_run32_eq : (box27696_13_gram54_run0.bind (run row27696Orientation.signs 7 0x75ba32a995b6b576a39561757162)) = box27696_13_gram54_run32 := by decide +kernel

private theorem box27696_13_gram54_run : box27696_13_gram53_left.bind (run row27696Orientation.signs 39 0x75ba32a995b6b576a395617571622130321075ba95b6b5762130321075ba32a9b576a3952130321075ba95b6b576a9b2213075baa287a3867186b5769276327675baa6b786b782b797b6b576b276) = box27696_13_gram54_run32 :=
  run_from_eq row27696Orientation.signs 32 7 0x75ba32a995b6b576a395617571622130321075ba95b6b5762130321075ba32a9b576a3952130321075ba95b6b576a9b2213075baa287a3867186b5769276327675baa6b786b782b797b6b576b276 box27696_13_gram54_run0_eq (box27696_13_gram54_run32_eq)

private def box27696_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram54_run32 0 0 7 11 (-93975626390081) false).map Grid.toRows)
private def box27696_13_gram54_left : Option (Grid 12) := box27696_13_gram54_leftRows.map Grid.ofRows
private theorem box27696_13_gram54_left_eq : splitChild? row27696Orientation.signs box27696_13_gram54_run32 0 0 7 11 (-93975626390081) false = box27696_13_gram54_left := by decide +kernel

private def box27696_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram54_run32 0 0 7 11 (-93975626390081) true).map Grid.toRows)
private def box27696_13_gram54_right : Option (Grid 12) := box27696_13_gram54_rightRows.map Grid.ofRows
private theorem box27696_13_gram54_right_eq : splitChild? row27696Orientation.signs box27696_13_gram54_run32 0 0 7 11 (-93975626390081) true = box27696_13_gram54_right := by decide +kernel

private def box27696_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram54_left.bind (run row27696Orientation.signs 32 0x91749753915391b295a2716261527351523153212130532075ba32a9a386b5765276a395a9b27162325152315031532150212130321075ba63a932a9a287a9b695b6a386b5769276527661a5a395a9b2a1b22130321075ba32a9a3b8a8b7a6b782b797b695b6b576b276b176a395b3a2716221303210))).map Grid.toRows)
private def box27696_13_gram55_run0 : Option (Grid 12) := box27696_13_gram55_run0Rows.map Grid.ofRows
private theorem box27696_13_gram55_run0_eq : (box27696_13_gram54_left.bind (run row27696Orientation.signs 32 0x91749753915391b295a2716261527351523153212130532075ba32a9a386b5765276a395a9b27162325152315031532150212130321075ba63a932a9a287a9b695b6a386b5769276527661a5a395a9b2a1b22130321075ba32a9a3b8a8b7a6b782b797b695b6b576b276b176a395b3a2716221303210)) = box27696_13_gram55_run0 := by decide +kernel

private def box27696_13_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram55_run0.bind (run row27696Orientation.signs 27 0x91749753915391b295a2716261527351523153212130532075ba32a9a386b5765276a395a9b271623251523150315321502121303210))).map Grid.toRows)
private def box27696_13_gram55_run32 : Option (Grid 12) := box27696_13_gram55_run32Rows.map Grid.ofRows
private theorem box27696_13_gram55_run32_eq : (box27696_13_gram55_run0.bind (run row27696Orientation.signs 27 0x91749753915391b295a2716261527351523153212130532075ba32a9a386b5765276a395a9b271623251523150315321502121303210)) = box27696_13_gram55_run32 := by decide +kernel

private theorem box27696_13_gram55_run : box27696_13_gram54_left.bind (run row27696Orientation.signs 59 0x91749753915391b295a2716261527351523153212130532075ba32a9a386b5765276a395a9b27162325152315031532150212130321075ba63a932a9a287a9b695b6a386b5769276527661a5a395a9b2a1b22130321075ba32a9a3b8a8b7a6b782b797b695b6b576b276b176a395b3a2716221303210) = box27696_13_gram55_run32 :=
  run_from_eq row27696Orientation.signs 32 27 0x91749753915391b295a2716261527351523153212130532075ba32a9a386b5765276a395a9b27162325152315031532150212130321075ba63a932a9a287a9b695b6a386b5769276527661a5a395a9b2a1b22130321075ba32a9a3b8a8b7a6b782b797b695b6b576b276b176a395b3a2716221303210 box27696_13_gram55_run0_eq (box27696_13_gram55_run32_eq)

def box27696_13_gram55 : Tree 12 := .close 59 0x91749753915391b295a2716261527351523153212130532075ba32a9a386b5765276a395a9b27162325152315031532150212130321075ba63a932a9a287a9b695b6a386b5769276527661a5a395a9b2a1b22130321075ba32a9a3b8a8b7a6b782b797b695b6b576b276b176a395b3a2716221303210
private theorem box27696_13_gram55_checked : box27696_13_gram55.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram54_left = true :=
  Tree.checkToFrom_close_eq box27696_13_gram55_run (by decide +kernel)

private def box27696_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram54_right.bind (run row27696Orientation.signs 32 0x719661a5a19571949174a193a1b2b19271622130321032a995b6a386b57691a561a5a3959174a193a9b2a1b27162213075ba63a932a9a287a9b695b6b5a6a386927691a5a395a1b2a8b7a6b786b782b797b695b6b576b276b176))).map Grid.toRows)
private def box27696_13_gram56_run0 : Option (Grid 12) := box27696_13_gram56_run0Rows.map Grid.ofRows
private theorem box27696_13_gram56_run0_eq : (box27696_13_gram54_right.bind (run row27696Orientation.signs 32 0x719661a5a19571949174a193a1b2b19271622130321032a995b6a386b57691a561a5a3959174a193a9b2a1b27162213075ba63a932a9a287a9b695b6b5a6a386927691a5a395a1b2a8b7a6b786b782b797b695b6b576b276b176)) = box27696_13_gram56_run0 := by decide +kernel

private def box27696_13_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram56_run0.bind (run row27696Orientation.signs 13 0x719661a5a19571949174a193a1b2b19271622130321032a995b6))).map Grid.toRows)
private def box27696_13_gram56_run32 : Option (Grid 12) := box27696_13_gram56_run32Rows.map Grid.ofRows
private theorem box27696_13_gram56_run32_eq : (box27696_13_gram56_run0.bind (run row27696Orientation.signs 13 0x719661a5a19571949174a193a1b2b19271622130321032a995b6)) = box27696_13_gram56_run32 := by decide +kernel

private theorem box27696_13_gram56_run : box27696_13_gram54_right.bind (run row27696Orientation.signs 45 0x719661a5a19571949174a193a1b2b19271622130321032a995b6a386b57691a561a5a3959174a193a9b2a1b27162213075ba63a932a9a287a9b695b6b5a6a386927691a5a395a1b2a8b7a6b786b782b797b695b6b576b276b176) = box27696_13_gram56_run32 :=
  run_from_eq row27696Orientation.signs 32 13 0x719661a5a19571949174a193a1b2b19271622130321032a995b6a386b57691a561a5a3959174a193a9b2a1b27162213075ba63a932a9a287a9b695b6b5a6a386927691a5a395a1b2a8b7a6b786b782b797b695b6b576b276b176 box27696_13_gram56_run0_eq (box27696_13_gram56_run32_eq)

def box27696_13_gram56 : Tree 12 := .close 45 0x719661a5a19571949174a193a1b2b19271622130321032a995b6a386b57691a561a5a3959174a193a9b2a1b27162213075ba63a932a9a287a9b695b6b5a6a386927691a5a395a1b2a8b7a6b786b782b797b695b6b576b276b176
private theorem box27696_13_gram56_checked : box27696_13_gram56.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram54_right = true :=
  Tree.checkToFrom_close_eq box27696_13_gram56_run (by decide +kernel)

def box27696_13_gram54 : Tree 12 := .split 39 0x75ba32a995b6b576a395617571622130321075ba95b6b5762130321075ba32a9b576a3952130321075ba95b6b576a9b2213075baa287a3867186b5769276327675baa6b786b782b797b6b576b276 7 11 (-93975626390081) box27696_13_gram55 box27696_13_gram56
private theorem box27696_13_gram54_checked : box27696_13_gram54.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram53_left = true :=
  Tree.checkToFrom_split_eq box27696_13_gram54_run box27696_13_gram54_left_eq box27696_13_gram54_right_eq box27696_13_gram55_checked box27696_13_gram56_checked

private def box27696_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram53_right.bind (run row27696Orientation.signs 32 0x61722130321032a9a3b82176b3a26172b3212130321032a9a3867186b176a395a9b271622130321032a986b7a287a3869276a395a9b286722130a6b7a2b782b797b695b6b576b27692763276))).map Grid.toRows)
private def box27696_13_gram57_run0 : Option (Grid 12) := box27696_13_gram57_run0Rows.map Grid.ofRows
private theorem box27696_13_gram57_run0_eq : (box27696_13_gram53_right.bind (run row27696Orientation.signs 32 0x61722130321032a9a3b82176b3a26172b3212130321032a9a3867186b176a395a9b271622130321032a986b7a287a3869276a395a9b286722130a6b7a2b782b797b695b6b576b27692763276)) = box27696_13_gram57_run0 := by decide +kernel

private def box27696_13_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram57_run0.bind (run row27696Orientation.signs 6 0x61722130321032a9a3b82176))).map Grid.toRows)
private def box27696_13_gram57_run32 : Option (Grid 12) := box27696_13_gram57_run32Rows.map Grid.ofRows
private theorem box27696_13_gram57_run32_eq : (box27696_13_gram57_run0.bind (run row27696Orientation.signs 6 0x61722130321032a9a3b82176)) = box27696_13_gram57_run32 := by decide +kernel

private theorem box27696_13_gram57_run : box27696_13_gram53_right.bind (run row27696Orientation.signs 38 0x61722130321032a9a3b82176b3a26172b3212130321032a9a3867186b176a395a9b271622130321032a986b7a287a3869276a395a9b286722130a6b7a2b782b797b695b6b576b27692763276) = box27696_13_gram57_run32 :=
  run_from_eq row27696Orientation.signs 32 6 0x61722130321032a9a3b82176b3a26172b3212130321032a9a3867186b176a395a9b271622130321032a986b7a287a3869276a395a9b286722130a6b7a2b782b797b695b6b576b27692763276 box27696_13_gram57_run0_eq (box27696_13_gram57_run32_eq)

def box27696_13_gram57 : Tree 12 := .close 38 0x61722130321032a9a3b82176b3a26172b3212130321032a9a3867186b176a395a9b271622130321032a986b7a287a3869276a395a9b286722130a6b7a2b782b797b695b6b576b27692763276
private theorem box27696_13_gram57_checked : box27696_13_gram57.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box27696_13_gram57_run (by decide +kernel)

def box27696_13_gram53 : Tree 12 := .split 13 0x8261321021303210213032102130a38632767385618585baa8b7 6 7 (87443065216760) box27696_13_gram54 box27696_13_gram57
private theorem box27696_13_gram53_checked : box27696_13_gram53.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram49_right = true :=
  Tree.checkToFrom_split_eq box27696_13_gram53_run box27696_13_gram53_left_eq box27696_13_gram53_right_eq box27696_13_gram54_checked box27696_13_gram57_checked

def box27696_13_gram49 : Tree 12 := .split 5 0x5296927675ba97b6b576 7 11 (-98990800554032) box27696_13_gram50 box27696_13_gram53
theorem box27696_13_gram49_checked : box27696_13_gram49.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box27696_13_gram49_run box27696_13_gram49_left_eq box27696_13_gram49_right_eq box27696_13_gram50_checked box27696_13_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
