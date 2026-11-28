module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram20_right.bind (run row36647Orientation.signs 7 0x4251216561546194915461529564))).map Grid.toRows)
private def box36647_11_gram34_run0 : Option (Grid 11) := box36647_11_gram34_run0Rows.map Grid.ofRows
private theorem box36647_11_gram34_run0_eq : (box36647_11_gram20_right.bind (run row36647Orientation.signs 7 0x4251216561546194915461529564)) = box36647_11_gram34_run0 := by decide +kernel

private theorem box36647_11_gram34_run : box36647_11_gram20_right.bind (run row36647Orientation.signs 7 0x4251216561546194915461529564) = box36647_11_gram34_run0 :=
  box36647_11_gram34_run0_eq

private def box36647_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram34_run0 0 0 4 6 (-174423483979418) false).map Grid.toRows)
private def box36647_11_gram34_left : Option (Grid 11) := box36647_11_gram34_leftRows.map Grid.ofRows
private theorem box36647_11_gram34_left_eq : splitChild? row36647Orientation.signs box36647_11_gram34_run0 0 0 4 6 (-174423483979418) false = box36647_11_gram34_left := by decide +kernel

private def box36647_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram34_run0 0 0 4 6 (-174423483979418) true).map Grid.toRows)
private def box36647_11_gram34_right : Option (Grid 11) := box36647_11_gram34_rightRows.map Grid.ofRows
private theorem box36647_11_gram34_right_eq : splitChild? row36647Orientation.signs box36647_11_gram34_run0 0 0 4 6 (-174423483979418) true = box36647_11_gram34_right := by decide +kernel

private def box36647_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram34_left.bind (run row36647Orientation.signs 3 0xa45242658694))).map Grid.toRows)
private def box36647_11_gram35_run0 : Option (Grid 11) := box36647_11_gram35_run0Rows.map Grid.ofRows
private theorem box36647_11_gram35_run0_eq : (box36647_11_gram34_left.bind (run row36647Orientation.signs 3 0xa45242658694)) = box36647_11_gram35_run0 := by decide +kernel

private theorem box36647_11_gram35_run : box36647_11_gram34_left.bind (run row36647Orientation.signs 3 0xa45242658694) = box36647_11_gram35_run0 :=
  box36647_11_gram35_run0_eq

private def box36647_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram35_run0 0 0 4 5 (37184014893587) false).map Grid.toRows)
private def box36647_11_gram35_left : Option (Grid 11) := box36647_11_gram35_leftRows.map Grid.ofRows
private theorem box36647_11_gram35_left_eq : splitChild? row36647Orientation.signs box36647_11_gram35_run0 0 0 4 5 (37184014893587) false = box36647_11_gram35_left := by decide +kernel

private def box36647_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram35_run0 0 0 4 5 (37184014893587) true).map Grid.toRows)
private def box36647_11_gram35_right : Option (Grid 11) := box36647_11_gram35_rightRows.map Grid.ofRows
private theorem box36647_11_gram35_right_eq : splitChild? row36647Orientation.signs box36647_11_gram35_run0 0 0 4 5 (37184014893587) true = box36647_11_gram35_right := by decide +kernel

private def box36647_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram35_left.bind (run row36647Orientation.signs 2 0xa4654251))).map Grid.toRows)
private def box36647_11_gram36_run0 : Option (Grid 11) := box36647_11_gram36_run0Rows.map Grid.ofRows
private theorem box36647_11_gram36_run0_eq : (box36647_11_gram35_left.bind (run row36647Orientation.signs 2 0xa4654251)) = box36647_11_gram36_run0 := by decide +kernel

private theorem box36647_11_gram36_run : box36647_11_gram35_left.bind (run row36647Orientation.signs 2 0xa4654251) = box36647_11_gram36_run0 :=
  box36647_11_gram36_run0_eq

private def box36647_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram36_run0 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram36_left : Option (Grid 11) := box36647_11_gram36_leftRows.map Grid.ofRows
private theorem box36647_11_gram36_left_eq : splitChild? row36647Orientation.signs box36647_11_gram36_run0 0 0 4 6 (-186899799350857) false = box36647_11_gram36_left := by decide +kernel

private def box36647_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram36_run0 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram36_right : Option (Grid 11) := box36647_11_gram36_rightRows.map Grid.ofRows
private theorem box36647_11_gram36_right_eq : splitChild? row36647Orientation.signs box36647_11_gram36_run0 0 0 4 6 (-186899799350857) true = box36647_11_gram36_right := by decide +kernel

private def box36647_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram36_left.bind (run row36647Orientation.signs 8 0x975495737453934243515341312053974385937532549341534131205397438532549341312053973254934253974385938243a8539785a682a6a38595749864865474929382539785a682a69864865472547492938285a682a6986486547254749285a6865485a68564865492549154215485a642a67495a465426586a486949564))).map Grid.toRows)
private def box36647_11_gram37_run0 : Option (Grid 11) := box36647_11_gram37_run0Rows.map Grid.ofRows
private theorem box36647_11_gram37_run0_eq : (box36647_11_gram36_left.bind (run row36647Orientation.signs 8 0x975495737453934243515341312053974385937532549341534131205397438532549341312053973254934253974385938243a8539785a682a6a38595749864865474929382539785a682a69864865472547492938285a682a6986486547254749285a6865485a68564865492549154215485a642a67495a465426586a486949564)) = box36647_11_gram37_run0 := by decide +kernel

private def box36647_11_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram37_run0.bind (run row36647Orientation.signs 8 0x975495737453934243515341312053974385937532549341534131205397438532549341312053973254934253974385938243a8539785a682a6a38595749864865474929382539785a682a69864865472547492938285a682a6986486547254749285a6865485a685648654925491542154))).map Grid.toRows)
private def box36647_11_gram37_run8 : Option (Grid 11) := box36647_11_gram37_run8Rows.map Grid.ofRows
private theorem box36647_11_gram37_run8_eq : (box36647_11_gram37_run0.bind (run row36647Orientation.signs 8 0x975495737453934243515341312053974385937532549341534131205397438532549341312053973254934253974385938243a8539785a682a6a38595749864865474929382539785a682a69864865472547492938285a682a6986486547254749285a6865485a685648654925491542154)) = box36647_11_gram37_run8 := by decide +kernel

private def box36647_11_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram37_run8.bind (run row36647Orientation.signs 8 0x975495737453934243515341312053974385937532549341534131205397438532549341312053973254934253974385938243a8539785a682a6a38595749864865474929382539785a682a69864865472547492938285a682a69864865472547492))).map Grid.toRows)
private def box36647_11_gram37_run16 : Option (Grid 11) := box36647_11_gram37_run16Rows.map Grid.ofRows
private theorem box36647_11_gram37_run16_eq : (box36647_11_gram37_run8.bind (run row36647Orientation.signs 8 0x975495737453934243515341312053974385937532549341534131205397438532549341312053973254934253974385938243a8539785a682a6a38595749864865474929382539785a682a69864865472547492938285a682a69864865472547492)) = box36647_11_gram37_run16 := by decide +kernel

private def box36647_11_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram37_run16.bind (run row36647Orientation.signs 8 0x975495737453934243515341312053974385937532549341534131205397438532549341312053973254934253974385938243a8539785a682a6a38595749864865474929382539785a682a6986486547254))).map Grid.toRows)
private def box36647_11_gram37_run24 : Option (Grid 11) := box36647_11_gram37_run24Rows.map Grid.ofRows
private theorem box36647_11_gram37_run24_eq : (box36647_11_gram37_run16.bind (run row36647Orientation.signs 8 0x975495737453934243515341312053974385937532549341534131205397438532549341312053973254934253974385938243a8539785a682a6a38595749864865474929382539785a682a6986486547254)) = box36647_11_gram37_run24 := by decide +kernel

private def box36647_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram37_run24.bind (run row36647Orientation.signs 8 0x975495737453934243515341312053974385937532549341534131205397438532549341312053973254934253974385938243a8539785a682a6a385957498648654))).map Grid.toRows)
private def box36647_11_gram37_run32 : Option (Grid 11) := box36647_11_gram37_run32Rows.map Grid.ofRows
private theorem box36647_11_gram37_run32_eq : (box36647_11_gram37_run24.bind (run row36647Orientation.signs 8 0x975495737453934243515341312053974385937532549341534131205397438532549341312053973254934253974385938243a8539785a682a6a385957498648654)) = box36647_11_gram37_run32 := by decide +kernel

private def box36647_11_gram37_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram37_run32.bind (run row36647Orientation.signs 8 0x9754957374539342435153413120539743859375325493415341312053974385325493413120539732549342539743859382))).map Grid.toRows)
private def box36647_11_gram37_run40 : Option (Grid 11) := box36647_11_gram37_run40Rows.map Grid.ofRows
private theorem box36647_11_gram37_run40_eq : (box36647_11_gram37_run32.bind (run row36647Orientation.signs 8 0x9754957374539342435153413120539743859375325493415341312053974385325493413120539732549342539743859382)) = box36647_11_gram37_run40 := by decide +kernel

private def box36647_11_gram37_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram37_run40.bind (run row36647Orientation.signs 8 0x97549573745393424351534131205397438593753254934153413120539743853254))).map Grid.toRows)
private def box36647_11_gram37_run48 : Option (Grid 11) := box36647_11_gram37_run48Rows.map Grid.ofRows
private theorem box36647_11_gram37_run48_eq : (box36647_11_gram37_run40.bind (run row36647Orientation.signs 8 0x97549573745393424351534131205397438593753254934153413120539743853254)) = box36647_11_gram37_run48 := by decide +kernel

private def box36647_11_gram37_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram37_run48.bind (run row36647Orientation.signs 8 0x975495737453934243515341312053974385))).map Grid.toRows)
private def box36647_11_gram37_run56 : Option (Grid 11) := box36647_11_gram37_run56Rows.map Grid.ofRows
private theorem box36647_11_gram37_run56_eq : (box36647_11_gram37_run48.bind (run row36647Orientation.signs 8 0x975495737453934243515341312053974385)) = box36647_11_gram37_run56 := by decide +kernel

private def box36647_11_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram37_run56.bind (run row36647Orientation.signs 1 0x9754))).map Grid.toRows)
private def box36647_11_gram37_run64 : Option (Grid 11) := box36647_11_gram37_run64Rows.map Grid.ofRows
private theorem box36647_11_gram37_run64_eq : (box36647_11_gram37_run56.bind (run row36647Orientation.signs 1 0x9754)) = box36647_11_gram37_run64 := by decide +kernel

private theorem box36647_11_gram37_run : box36647_11_gram36_left.bind (run row36647Orientation.signs 65 0x975495737453934243515341312053974385937532549341534131205397438532549341312053973254934253974385938243a8539785a682a6a38595749864865474929382539785a682a69864865472547492938285a682a6986486547254749285a6865485a68564865492549154215485a642a67495a465426586a486949564) = box36647_11_gram37_run64 :=
  run_from_eq row36647Orientation.signs 8 57 0x975495737453934243515341312053974385937532549341534131205397438532549341312053973254934253974385938243a8539785a682a6a38595749864865474929382539785a682a69864865472547492938285a682a6986486547254749285a6865485a68564865492549154215485a642a67495a465426586a486949564 box36647_11_gram37_run0_eq (run_from_eq row36647Orientation.signs 8 49 0x975495737453934243515341312053974385937532549341534131205397438532549341312053973254934253974385938243a8539785a682a6a38595749864865474929382539785a682a69864865472547492938285a682a6986486547254749285a6865485a685648654925491542154 box36647_11_gram37_run8_eq (run_from_eq row36647Orientation.signs 8 41 0x975495737453934243515341312053974385937532549341534131205397438532549341312053973254934253974385938243a8539785a682a6a38595749864865474929382539785a682a69864865472547492938285a682a69864865472547492 box36647_11_gram37_run16_eq (run_from_eq row36647Orientation.signs 8 33 0x975495737453934243515341312053974385937532549341534131205397438532549341312053973254934253974385938243a8539785a682a6a38595749864865474929382539785a682a6986486547254 box36647_11_gram37_run24_eq (run_from_eq row36647Orientation.signs 8 25 0x975495737453934243515341312053974385937532549341534131205397438532549341312053973254934253974385938243a8539785a682a6a385957498648654 box36647_11_gram37_run32_eq (run_from_eq row36647Orientation.signs 8 17 0x9754957374539342435153413120539743859375325493415341312053974385325493413120539732549342539743859382 box36647_11_gram37_run40_eq (run_from_eq row36647Orientation.signs 8 9 0x97549573745393424351534131205397438593753254934153413120539743853254 box36647_11_gram37_run48_eq (run_from_eq row36647Orientation.signs 8 1 0x975495737453934243515341312053974385 box36647_11_gram37_run56_eq (box36647_11_gram37_run64_eq))))))))

def box36647_11_gram37 : Tree 11 := .close 65 0x975495737453934243515341312053974385937532549341534131205397438532549341312053973254934253974385938243a8539785a682a6a38595749864865474929382539785a682a69864865472547492938285a682a6986486547254749285a6865485a68564865492549154215485a642a67495a465426586a486949564
private theorem box36647_11_gram37_checked : box36647_11_gram37.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram37_run (by decide +kernel)

private def box36647_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram36_right.bind (run row36647Orientation.signs 8 0x82737492874272548273749287427254749282a982a598647254749285a686a4a9649254426595648564))).map Grid.toRows)
private def box36647_11_gram38_run0 : Option (Grid 11) := box36647_11_gram38_run0Rows.map Grid.ofRows
private theorem box36647_11_gram38_run0_eq : (box36647_11_gram36_right.bind (run row36647Orientation.signs 8 0x82737492874272548273749287427254749282a982a598647254749285a686a4a9649254426595648564)) = box36647_11_gram38_run0 := by decide +kernel

private def box36647_11_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram38_run0.bind (run row36647Orientation.signs 8 0x82737492874272548273749287427254749282a982a598647254))).map Grid.toRows)
private def box36647_11_gram38_run8 : Option (Grid 11) := box36647_11_gram38_run8Rows.map Grid.ofRows
private theorem box36647_11_gram38_run8_eq : (box36647_11_gram38_run0.bind (run row36647Orientation.signs 8 0x82737492874272548273749287427254749282a982a598647254)) = box36647_11_gram38_run8 := by decide +kernel

private def box36647_11_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram38_run8.bind (run row36647Orientation.signs 5 0x82737492874272548273))).map Grid.toRows)
private def box36647_11_gram38_run16 : Option (Grid 11) := box36647_11_gram38_run16Rows.map Grid.ofRows
private theorem box36647_11_gram38_run16_eq : (box36647_11_gram38_run8.bind (run row36647Orientation.signs 5 0x82737492874272548273)) = box36647_11_gram38_run16 := by decide +kernel

private theorem box36647_11_gram38_run : box36647_11_gram36_right.bind (run row36647Orientation.signs 21 0x82737492874272548273749287427254749282a982a598647254749285a686a4a9649254426595648564) = box36647_11_gram38_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x82737492874272548273749287427254749282a982a598647254749285a686a4a9649254426595648564 box36647_11_gram38_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x82737492874272548273749287427254749282a982a598647254 box36647_11_gram38_run8_eq (box36647_11_gram38_run16_eq))

private def box36647_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram38_run16 0 0 5 6 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram38_left : Option (Grid 11) := box36647_11_gram38_leftRows.map Grid.ofRows
private theorem box36647_11_gram38_left_eq : splitChild? row36647Orientation.signs box36647_11_gram38_run16 0 0 5 6 (62136645636465) false = box36647_11_gram38_left := by decide +kernel

private def box36647_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram38_run16 0 0 5 6 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram38_right : Option (Grid 11) := box36647_11_gram38_rightRows.map Grid.ofRows
private theorem box36647_11_gram38_right_eq : splitChild? row36647Orientation.signs box36647_11_gram38_run16 0 0 5 6 (62136645636465) true = box36647_11_gram38_right := by decide +kernel

private def box36647_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram38_left.bind (run row36647Orientation.signs 8 0x521050979574708380737492809298428742904182a9a984a964986492547254915470838273749287424051502186a5a46542652165956485646154))).map Grid.toRows)
private def box36647_11_gram39_run0 : Option (Grid 11) := box36647_11_gram39_run0Rows.map Grid.ofRows
private theorem box36647_11_gram39_run0_eq : (box36647_11_gram38_left.bind (run row36647Orientation.signs 8 0x521050979574708380737492809298428742904182a9a984a964986492547254915470838273749287424051502186a5a46542652165956485646154)) = box36647_11_gram39_run0 := by decide +kernel

private def box36647_11_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram39_run0.bind (run row36647Orientation.signs 8 0x521050979574708380737492809298428742904182a9a984a964986492547254915470838273749287424051))).map Grid.toRows)
private def box36647_11_gram39_run8 : Option (Grid 11) := box36647_11_gram39_run8Rows.map Grid.ofRows
private theorem box36647_11_gram39_run8_eq : (box36647_11_gram39_run0.bind (run row36647Orientation.signs 8 0x521050979574708380737492809298428742904182a9a984a964986492547254915470838273749287424051)) = box36647_11_gram39_run8 := by decide +kernel

private def box36647_11_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram39_run8.bind (run row36647Orientation.signs 8 0x521050979574708380737492809298428742904182a9a984a9649864))).map Grid.toRows)
private def box36647_11_gram39_run16 : Option (Grid 11) := box36647_11_gram39_run16Rows.map Grid.ofRows
private theorem box36647_11_gram39_run16_eq : (box36647_11_gram39_run8.bind (run row36647Orientation.signs 8 0x521050979574708380737492809298428742904182a9a984a9649864)) = box36647_11_gram39_run16 := by decide +kernel

private def box36647_11_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram39_run16.bind (run row36647Orientation.signs 6 0x521050979574708380737492))).map Grid.toRows)
private def box36647_11_gram39_run24 : Option (Grid 11) := box36647_11_gram39_run24Rows.map Grid.ofRows
private theorem box36647_11_gram39_run24_eq : (box36647_11_gram39_run16.bind (run row36647Orientation.signs 6 0x521050979574708380737492)) = box36647_11_gram39_run24 := by decide +kernel

private theorem box36647_11_gram39_run : box36647_11_gram38_left.bind (run row36647Orientation.signs 30 0x521050979574708380737492809298428742904182a9a984a964986492547254915470838273749287424051502186a5a46542652165956485646154) = box36647_11_gram39_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x521050979574708380737492809298428742904182a9a984a964986492547254915470838273749287424051502186a5a46542652165956485646154 box36647_11_gram39_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x521050979574708380737492809298428742904182a9a984a964986492547254915470838273749287424051 box36647_11_gram39_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x521050979574708380737492809298428742904182a9a984a9649864 box36647_11_gram39_run16_eq (box36647_11_gram39_run24_eq)))

def box36647_11_gram39 : Tree 11 := .close 30 0x521050979574708380737492809298428742904182a9a984a964986492547254915470838273749287424051502186a5a46542652165956485646154
private theorem box36647_11_gram39_checked : box36647_11_gram39.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram39_run (by decide +kernel)

private def box36647_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram38_right.bind (run row36647Orientation.signs 8 0x547374924382437253413270312082a9329882a6928686a5a984a964986486547254708382734382937243728742854243a885a682a686a5a465a265426521657254615482738742))).map Grid.toRows)
private def box36647_11_gram40_run0 : Option (Grid 11) := box36647_11_gram40_run0Rows.map Grid.ofRows
private theorem box36647_11_gram40_run0_eq : (box36647_11_gram38_right.bind (run row36647Orientation.signs 8 0x547374924382437253413270312082a9329882a6928686a5a984a964986486547254708382734382937243728742854243a885a682a686a5a465a265426521657254615482738742)) = box36647_11_gram40_run0 := by decide +kernel

private def box36647_11_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram40_run0.bind (run row36647Orientation.signs 8 0x547374924382437253413270312082a9329882a6928686a5a984a964986486547254708382734382937243728742854243a885a682a686a5))).map Grid.toRows)
private def box36647_11_gram40_run8 : Option (Grid 11) := box36647_11_gram40_run8Rows.map Grid.ofRows
private theorem box36647_11_gram40_run8_eq : (box36647_11_gram40_run0.bind (run row36647Orientation.signs 8 0x547374924382437253413270312082a9329882a6928686a5a984a964986486547254708382734382937243728742854243a885a682a686a5)) = box36647_11_gram40_run8 := by decide +kernel

private def box36647_11_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram40_run8.bind (run row36647Orientation.signs 8 0x547374924382437253413270312082a9329882a6928686a5a984a964986486547254708382734382))).map Grid.toRows)
private def box36647_11_gram40_run16 : Option (Grid 11) := box36647_11_gram40_run16Rows.map Grid.ofRows
private theorem box36647_11_gram40_run16_eq : (box36647_11_gram40_run8.bind (run row36647Orientation.signs 8 0x547374924382437253413270312082a9329882a6928686a5a984a964986486547254708382734382)) = box36647_11_gram40_run16 := by decide +kernel

private def box36647_11_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram40_run16.bind (run row36647Orientation.signs 8 0x547374924382437253413270312082a9329882a6928686a5))).map Grid.toRows)
private def box36647_11_gram40_run24 : Option (Grid 11) := box36647_11_gram40_run24Rows.map Grid.ofRows
private theorem box36647_11_gram40_run24_eq : (box36647_11_gram40_run16.bind (run row36647Orientation.signs 8 0x547374924382437253413270312082a9329882a6928686a5)) = box36647_11_gram40_run24 := by decide +kernel

private def box36647_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram40_run24.bind (run row36647Orientation.signs 4 0x5473749243824372))).map Grid.toRows)
private def box36647_11_gram40_run32 : Option (Grid 11) := box36647_11_gram40_run32Rows.map Grid.ofRows
private theorem box36647_11_gram40_run32_eq : (box36647_11_gram40_run24.bind (run row36647Orientation.signs 4 0x5473749243824372)) = box36647_11_gram40_run32 := by decide +kernel

private theorem box36647_11_gram40_run : box36647_11_gram38_right.bind (run row36647Orientation.signs 36 0x547374924382437253413270312082a9329882a6928686a5a984a964986486547254708382734382937243728742854243a885a682a686a5a465a265426521657254615482738742) = box36647_11_gram40_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x547374924382437253413270312082a9329882a6928686a5a984a964986486547254708382734382937243728742854243a885a682a686a5a465a265426521657254615482738742 box36647_11_gram40_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x547374924382437253413270312082a9329882a6928686a5a984a964986486547254708382734382937243728742854243a885a682a686a5 box36647_11_gram40_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x547374924382437253413270312082a9329882a6928686a5a984a964986486547254708382734382 box36647_11_gram40_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x547374924382437253413270312082a9329882a6928686a5 box36647_11_gram40_run24_eq (box36647_11_gram40_run32_eq))))

def box36647_11_gram40 : Tree 11 := .close 36 0x547374924382437253413270312082a9329882a6928686a5a984a964986486547254708382734382937243728742854243a885a682a686a5a465a265426521657254615482738742
private theorem box36647_11_gram40_checked : box36647_11_gram40.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram40_run (by decide +kernel)

def box36647_11_gram38 : Tree 11 := .split 21 0x82737492874272548273749287427254749282a982a598647254749285a686a4a9649254426595648564 5 6 (62136645636465) box36647_11_gram39 box36647_11_gram40
private theorem box36647_11_gram38_checked : box36647_11_gram38.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram38_run box36647_11_gram38_left_eq box36647_11_gram38_right_eq box36647_11_gram39_checked box36647_11_gram40_checked

def box36647_11_gram36 : Tree 11 := .split 2 0xa4654251 4 6 (-186899799350857) box36647_11_gram37 box36647_11_gram38
private theorem box36647_11_gram36_checked : box36647_11_gram36.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram36_run box36647_11_gram36_left_eq box36647_11_gram36_right_eq box36647_11_gram37_checked box36647_11_gram38_checked

private def box36647_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram35_right.bind (run row36647Orientation.signs 5 0x32103120216561544251))).map Grid.toRows)
private def box36647_11_gram41_run0 : Option (Grid 11) := box36647_11_gram41_run0Rows.map Grid.ofRows
private theorem box36647_11_gram41_run0_eq : (box36647_11_gram35_right.bind (run row36647Orientation.signs 5 0x32103120216561544251)) = box36647_11_gram41_run0 := by decide +kernel

private theorem box36647_11_gram41_run : box36647_11_gram35_right.bind (run row36647Orientation.signs 5 0x32103120216561544251) = box36647_11_gram41_run0 :=
  box36647_11_gram41_run0_eq

private def box36647_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram41_run0 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram41_left : Option (Grid 11) := box36647_11_gram41_leftRows.map Grid.ofRows
private theorem box36647_11_gram41_left_eq : splitChild? row36647Orientation.signs box36647_11_gram41_run0 0 0 4 6 (-186899799350857) false = box36647_11_gram41_left := by decide +kernel

private def box36647_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram41_run0 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram41_right : Option (Grid 11) := box36647_11_gram41_rightRows.map Grid.ofRows
private theorem box36647_11_gram41_right_eq : splitChild? row36647Orientation.signs box36647_11_gram41_run0 0 0 4 6 (-186899799350857) true = box36647_11_gram41_right := by decide +kernel

private def box36647_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram41_left.bind (run row36647Orientation.signs 7 0x85a6865485a686a48564a4658694))).map Grid.toRows)
private def box36647_11_gram42_run0 : Option (Grid 11) := box36647_11_gram42_run0Rows.map Grid.ofRows
private theorem box36647_11_gram42_run0_eq : (box36647_11_gram41_left.bind (run row36647Orientation.signs 7 0x85a6865485a686a48564a4658694)) = box36647_11_gram42_run0 := by decide +kernel

private theorem box36647_11_gram42_run : box36647_11_gram41_left.bind (run row36647Orientation.signs 7 0x85a6865485a686a48564a4658694) = box36647_11_gram42_run0 :=
  box36647_11_gram42_run0_eq

private def box36647_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram42_run0 0 0 5 6 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram42_left : Option (Grid 11) := box36647_11_gram42_leftRows.map Grid.ofRows
private theorem box36647_11_gram42_left_eq : splitChild? row36647Orientation.signs box36647_11_gram42_run0 0 0 5 6 (62136645636465) false = box36647_11_gram42_left := by decide +kernel

private def box36647_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram42_run0 0 0 5 6 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram42_right : Option (Grid 11) := box36647_11_gram42_rightRows.map Grid.ofRows
private theorem box36647_11_gram42_right_eq : splitChild? row36647Orientation.signs box36647_11_gram42_run0 0 0 5 6 (62136645636465) true = box36647_11_gram42_right := by decide +kernel

private def box36647_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram42_left.bind (run row36647Orientation.signs 8 0x72107154708374928742804172548154749285a682a681a6865492544051502185a6426521659564856486546154))).map Grid.toRows)
private def box36647_11_gram43_run0 : Option (Grid 11) := box36647_11_gram43_run0Rows.map Grid.ofRows
private theorem box36647_11_gram43_run0_eq : (box36647_11_gram42_left.bind (run row36647Orientation.signs 8 0x72107154708374928742804172548154749285a682a681a6865492544051502185a6426521659564856486546154)) = box36647_11_gram43_run0 := by decide +kernel

private def box36647_11_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram43_run0.bind (run row36647Orientation.signs 8 0x72107154708374928742804172548154749285a682a681a6865492544051))).map Grid.toRows)
private def box36647_11_gram43_run8 : Option (Grid 11) := box36647_11_gram43_run8Rows.map Grid.ofRows
private theorem box36647_11_gram43_run8_eq : (box36647_11_gram43_run0.bind (run row36647Orientation.signs 8 0x72107154708374928742804172548154749285a682a681a6865492544051)) = box36647_11_gram43_run8 := by decide +kernel

private def box36647_11_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram43_run8.bind (run row36647Orientation.signs 7 0x7210715470837492874280417254))).map Grid.toRows)
private def box36647_11_gram43_run16 : Option (Grid 11) := box36647_11_gram43_run16Rows.map Grid.ofRows
private theorem box36647_11_gram43_run16_eq : (box36647_11_gram43_run8.bind (run row36647Orientation.signs 7 0x7210715470837492874280417254)) = box36647_11_gram43_run16 := by decide +kernel

private theorem box36647_11_gram43_run : box36647_11_gram42_left.bind (run row36647Orientation.signs 23 0x72107154708374928742804172548154749285a682a681a6865492544051502185a6426521659564856486546154) = box36647_11_gram43_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x72107154708374928742804172548154749285a682a681a6865492544051502185a6426521659564856486546154 box36647_11_gram43_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x72107154708374928742804172548154749285a682a681a6865492544051 box36647_11_gram43_run8_eq (box36647_11_gram43_run16_eq))

def box36647_11_gram43 : Tree 11 := .close 23 0x72107154708374928742804172548154749285a682a681a6865492544051502185a6426521659564856486546154
private theorem box36647_11_gram43_checked : box36647_11_gram43.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram43_run (by decide +kernel)

private def box36647_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram42_right.bind (run row36647Orientation.signs 8 0x72107154708374928742804172548154749285a682a6865492544051502185a681a642652165956461546152))).map Grid.toRows)
private def box36647_11_gram44_run0 : Option (Grid 11) := box36647_11_gram44_run0Rows.map Grid.ofRows
private theorem box36647_11_gram44_run0_eq : (box36647_11_gram42_right.bind (run row36647Orientation.signs 8 0x72107154708374928742804172548154749285a682a6865492544051502185a681a642652165956461546152)) = box36647_11_gram44_run0 := by decide +kernel

private def box36647_11_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram44_run0.bind (run row36647Orientation.signs 8 0x72107154708374928742804172548154749285a682a6865492544051))).map Grid.toRows)
private def box36647_11_gram44_run8 : Option (Grid 11) := box36647_11_gram44_run8Rows.map Grid.ofRows
private theorem box36647_11_gram44_run8_eq : (box36647_11_gram44_run0.bind (run row36647Orientation.signs 8 0x72107154708374928742804172548154749285a682a6865492544051)) = box36647_11_gram44_run8 := by decide +kernel

private def box36647_11_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram44_run8.bind (run row36647Orientation.signs 6 0x721071547083749287428041))).map Grid.toRows)
private def box36647_11_gram44_run16 : Option (Grid 11) := box36647_11_gram44_run16Rows.map Grid.ofRows
private theorem box36647_11_gram44_run16_eq : (box36647_11_gram44_run8.bind (run row36647Orientation.signs 6 0x721071547083749287428041)) = box36647_11_gram44_run16 := by decide +kernel

private theorem box36647_11_gram44_run : box36647_11_gram42_right.bind (run row36647Orientation.signs 22 0x72107154708374928742804172548154749285a682a6865492544051502185a681a642652165956461546152) = box36647_11_gram44_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x72107154708374928742804172548154749285a682a6865492544051502185a681a642652165956461546152 box36647_11_gram44_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x72107154708374928742804172548154749285a682a6865492544051 box36647_11_gram44_run8_eq (box36647_11_gram44_run16_eq))

def box36647_11_gram44 : Tree 11 := .close 22 0x72107154708374928742804172548154749285a682a6865492544051502185a681a642652165956461546152
private theorem box36647_11_gram44_checked : box36647_11_gram44.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram44_run (by decide +kernel)

def box36647_11_gram42 : Tree 11 := .split 7 0x85a6865485a686a48564a4658694 5 6 (62136645636465) box36647_11_gram43 box36647_11_gram44
private theorem box36647_11_gram42_checked : box36647_11_gram42.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram41_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram42_run box36647_11_gram42_left_eq box36647_11_gram42_right_eq box36647_11_gram43_checked box36647_11_gram44_checked

private def box36647_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram41_right.bind (run row36647Orientation.signs 8 0x7254827374928742725482737492874243a872548273749287427254749282a998647254749285a682a686a4a9649254a46542659564))).map Grid.toRows)
private def box36647_11_gram45_run0 : Option (Grid 11) := box36647_11_gram45_run0Rows.map Grid.ofRows
private theorem box36647_11_gram45_run0_eq : (box36647_11_gram41_right.bind (run row36647Orientation.signs 8 0x7254827374928742725482737492874243a872548273749287427254749282a998647254749285a682a686a4a9649254a46542659564)) = box36647_11_gram45_run0 := by decide +kernel

private def box36647_11_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram45_run0.bind (run row36647Orientation.signs 8 0x7254827374928742725482737492874243a872548273749287427254749282a9986472547492))).map Grid.toRows)
private def box36647_11_gram45_run8 : Option (Grid 11) := box36647_11_gram45_run8Rows.map Grid.ofRows
private theorem box36647_11_gram45_run8_eq : (box36647_11_gram45_run0.bind (run row36647Orientation.signs 8 0x7254827374928742725482737492874243a872548273749287427254749282a9986472547492)) = box36647_11_gram45_run8 := by decide +kernel

private def box36647_11_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram45_run8.bind (run row36647Orientation.signs 8 0x7254827374928742725482737492874243a872548273))).map Grid.toRows)
private def box36647_11_gram45_run16 : Option (Grid 11) := box36647_11_gram45_run16Rows.map Grid.ofRows
private theorem box36647_11_gram45_run16_eq : (box36647_11_gram45_run8.bind (run row36647Orientation.signs 8 0x7254827374928742725482737492874243a872548273)) = box36647_11_gram45_run16 := by decide +kernel

private def box36647_11_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram45_run16.bind (run row36647Orientation.signs 3 0x725482737492))).map Grid.toRows)
private def box36647_11_gram45_run24 : Option (Grid 11) := box36647_11_gram45_run24Rows.map Grid.ofRows
private theorem box36647_11_gram45_run24_eq : (box36647_11_gram45_run16.bind (run row36647Orientation.signs 3 0x725482737492)) = box36647_11_gram45_run24 := by decide +kernel

private theorem box36647_11_gram45_run : box36647_11_gram41_right.bind (run row36647Orientation.signs 27 0x7254827374928742725482737492874243a872548273749287427254749282a998647254749285a682a686a4a9649254a46542659564) = box36647_11_gram45_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x7254827374928742725482737492874243a872548273749287427254749282a998647254749285a682a686a4a9649254a46542659564 box36647_11_gram45_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x7254827374928742725482737492874243a872548273749287427254749282a9986472547492 box36647_11_gram45_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x7254827374928742725482737492874243a872548273 box36647_11_gram45_run16_eq (box36647_11_gram45_run24_eq)))

private def box36647_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram45_run24 0 0 5 6 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram45_left : Option (Grid 11) := box36647_11_gram45_leftRows.map Grid.ofRows
private theorem box36647_11_gram45_left_eq : splitChild? row36647Orientation.signs box36647_11_gram45_run24 0 0 5 6 (62136645636465) false = box36647_11_gram45_left := by decide +kernel

private def box36647_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram45_run24 0 0 5 6 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram45_right : Option (Grid 11) := box36647_11_gram45_rightRows.map Grid.ofRows
private theorem box36647_11_gram45_right_eq : splitChild? row36647Orientation.signs box36647_11_gram45_run24 0 0 5 6 (62136645636465) true = box36647_11_gram45_right := by decide +kernel

private def box36647_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram45_left.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842904182a9a9649254915440515021a4654265216595646154))).map Grid.toRows)
private def box36647_11_gram46_run0 : Option (Grid 11) := box36647_11_gram46_run0Rows.map Grid.ofRows
private theorem box36647_11_gram46_run0_eq : (box36647_11_gram45_left.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842904182a9a9649254915440515021a4654265216595646154)) = box36647_11_gram46_run0 := by decide +kernel

private def box36647_11_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram46_run0.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842904182a9a9649254))).map Grid.toRows)
private def box36647_11_gram46_run8 : Option (Grid 11) := box36647_11_gram46_run8Rows.map Grid.ofRows
private theorem box36647_11_gram46_run8_eq : (box36647_11_gram46_run0.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842904182a9a9649254)) = box36647_11_gram46_run8 := by decide +kernel

private def box36647_11_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram46_run8.bind (run row36647Orientation.signs 3 0x721072547154))).map Grid.toRows)
private def box36647_11_gram46_run16 : Option (Grid 11) := box36647_11_gram46_run16Rows.map Grid.ofRows
private theorem box36647_11_gram46_run16_eq : (box36647_11_gram46_run8.bind (run row36647Orientation.signs 3 0x721072547154)) = box36647_11_gram46_run16 := by decide +kernel

private theorem box36647_11_gram46_run : box36647_11_gram45_left.bind (run row36647Orientation.signs 19 0x7210725471547083749280929842904182a9a9649254915440515021a4654265216595646154) = box36647_11_gram46_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x7210725471547083749280929842904182a9a9649254915440515021a4654265216595646154 box36647_11_gram46_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x7210725471547083749280929842904182a9a9649254 box36647_11_gram46_run8_eq (box36647_11_gram46_run16_eq))

def box36647_11_gram46 : Tree 11 := .close 19 0x7210725471547083749280929842904182a9a9649254915440515021a4654265216595646154
private theorem box36647_11_gram46_checked : box36647_11_gram46.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram46_run (by decide +kernel)

private def box36647_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram45_right.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a9806586a432843184a96498648654925480734382437260528742854260517021502182a943a885a681a686a5a465a2654265a1652165a3847154615470837492437261528542))).map Grid.toRows)
private def box36647_11_gram47_run0 : Option (Grid 11) := box36647_11_gram47_run0Rows.map Grid.ofRows
private theorem box36647_11_gram47_run0_eq : (box36647_11_gram45_right.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a9806586a432843184a96498648654925480734382437260528742854260517021502182a943a885a681a686a5a465a2654265a1652165a3847154615470837492437261528542)) = box36647_11_gram47_run0 := by decide +kernel

private def box36647_11_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram47_run0.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a9806586a432843184a96498648654925480734382437260528742854260517021502182a943a885a681a686a5a465a2654265a1652165))).map Grid.toRows)
private def box36647_11_gram47_run8 : Option (Grid 11) := box36647_11_gram47_run8Rows.map Grid.ofRows
private theorem box36647_11_gram47_run8_eq : (box36647_11_gram47_run0.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a9806586a432843184a96498648654925480734382437260528742854260517021502182a943a885a681a686a5a465a2654265a1652165)) = box36647_11_gram47_run8 := by decide +kernel

private def box36647_11_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram47_run8.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a9806586a432843184a96498648654925480734382437260528742854260517021502182a943a8))).map Grid.toRows)
private def box36647_11_gram47_run16 : Option (Grid 11) := box36647_11_gram47_run16Rows.map Grid.ofRows
private theorem box36647_11_gram47_run16_eq : (box36647_11_gram47_run8.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a9806586a432843184a96498648654925480734382437260528742854260517021502182a943a8)) = box36647_11_gram47_run16 := by decide +kernel

private def box36647_11_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram47_run16.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a9806586a432843184a964986486549254807343824372))).map Grid.toRows)
private def box36647_11_gram47_run24 : Option (Grid 11) := box36647_11_gram47_run24Rows.map Grid.ofRows
private theorem box36647_11_gram47_run24_eq : (box36647_11_gram47_run16.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a9806586a432843184a964986486549254807343824372)) = box36647_11_gram47_run24 := by decide +kernel

private def box36647_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram47_run24.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a9806586a43284))).map Grid.toRows)
private def box36647_11_gram47_run32 : Option (Grid 11) := box36647_11_gram47_run32Rows.map Grid.ofRows
private theorem box36647_11_gram47_run32_eq : (box36647_11_gram47_run24.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a9806586a43284)) = box36647_11_gram47_run32 := by decide +kernel

private def box36647_11_gram47_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram47_run32.bind (run row36647Orientation.signs 2 0x80212180))).map Grid.toRows)
private def box36647_11_gram47_run40 : Option (Grid 11) := box36647_11_gram47_run40Rows.map Grid.ofRows
private theorem box36647_11_gram47_run40_eq : (box36647_11_gram47_run32.bind (run row36647Orientation.signs 2 0x80212180)) = box36647_11_gram47_run40 := by decide +kernel

private theorem box36647_11_gram47_run : box36647_11_gram45_right.bind (run row36647Orientation.signs 42 0x80212180813081203120321082a9806586a432843184a96498648654925480734382437260528742854260517021502182a943a885a681a686a5a465a2654265a1652165a3847154615470837492437261528542) = box36647_11_gram47_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x80212180813081203120321082a9806586a432843184a96498648654925480734382437260528742854260517021502182a943a885a681a686a5a465a2654265a1652165a3847154615470837492437261528542 box36647_11_gram47_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x80212180813081203120321082a9806586a432843184a96498648654925480734382437260528742854260517021502182a943a885a681a686a5a465a2654265a1652165 box36647_11_gram47_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x80212180813081203120321082a9806586a432843184a96498648654925480734382437260528742854260517021502182a943a8 box36647_11_gram47_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x80212180813081203120321082a9806586a432843184a964986486549254807343824372 box36647_11_gram47_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x80212180813081203120321082a9806586a43284 box36647_11_gram47_run32_eq (box36647_11_gram47_run40_eq)))))

def box36647_11_gram47 : Tree 11 := .close 42 0x80212180813081203120321082a9806586a432843184a96498648654925480734382437260528742854260517021502182a943a885a681a686a5a465a2654265a1652165a3847154615470837492437261528542
private theorem box36647_11_gram47_checked : box36647_11_gram47.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram47_run (by decide +kernel)

def box36647_11_gram45 : Tree 11 := .split 27 0x7254827374928742725482737492874243a872548273749287427254749282a998647254749285a682a686a4a9649254a46542659564 5 6 (62136645636465) box36647_11_gram46 box36647_11_gram47
private theorem box36647_11_gram45_checked : box36647_11_gram45.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram41_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram45_run box36647_11_gram45_left_eq box36647_11_gram45_right_eq box36647_11_gram46_checked box36647_11_gram47_checked

def box36647_11_gram41 : Tree 11 := .split 5 0x32103120216561544251 4 6 (-186899799350857) box36647_11_gram42 box36647_11_gram45
private theorem box36647_11_gram41_checked : box36647_11_gram41.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram41_run box36647_11_gram41_left_eq box36647_11_gram41_right_eq box36647_11_gram42_checked box36647_11_gram45_checked

def box36647_11_gram35 : Tree 11 := .split 3 0xa45242658694 4 5 (37184014893587) box36647_11_gram36 box36647_11_gram41
private theorem box36647_11_gram35_checked : box36647_11_gram35.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram35_run box36647_11_gram35_left_eq box36647_11_gram35_right_eq box36647_11_gram36_checked box36647_11_gram41_checked

private def box36647_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram34_right.bind (run row36647Orientation.signs 2 0xa4524265))).map Grid.toRows)
private def box36647_11_gram48_run0 : Option (Grid 11) := box36647_11_gram48_run0Rows.map Grid.ofRows
private theorem box36647_11_gram48_run0_eq : (box36647_11_gram34_right.bind (run row36647Orientation.signs 2 0xa4524265)) = box36647_11_gram48_run0 := by decide +kernel

private theorem box36647_11_gram48_run : box36647_11_gram34_right.bind (run row36647Orientation.signs 2 0xa4524265) = box36647_11_gram48_run0 :=
  box36647_11_gram48_run0_eq

private def box36647_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram48_run0 0 0 4 5 (37184014893587) false).map Grid.toRows)
private def box36647_11_gram48_left : Option (Grid 11) := box36647_11_gram48_leftRows.map Grid.ofRows
private theorem box36647_11_gram48_left_eq : splitChild? row36647Orientation.signs box36647_11_gram48_run0 0 0 4 5 (37184014893587) false = box36647_11_gram48_left := by decide +kernel

private def box36647_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram48_run0 0 0 4 5 (37184014893587) true).map Grid.toRows)
private def box36647_11_gram48_right : Option (Grid 11) := box36647_11_gram48_rightRows.map Grid.ofRows
private theorem box36647_11_gram48_right_eq : splitChild? row36647Orientation.signs box36647_11_gram48_run0 0 0 4 5 (37184014893587) true = box36647_11_gram48_right := by decide +kernel

private def box36647_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram48_left.bind (run row36647Orientation.signs 8 0x725474924051502186a492542154a465426595644251))).map Grid.toRows)
private def box36647_11_gram49_run0 : Option (Grid 11) := box36647_11_gram49_run0Rows.map Grid.ofRows
private theorem box36647_11_gram49_run0_eq : (box36647_11_gram48_left.bind (run row36647Orientation.signs 8 0x725474924051502186a492542154a465426595644251)) = box36647_11_gram49_run0 := by decide +kernel

private def box36647_11_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram49_run0.bind (run row36647Orientation.signs 3 0x725474924051))).map Grid.toRows)
private def box36647_11_gram49_run8 : Option (Grid 11) := box36647_11_gram49_run8Rows.map Grid.ofRows
private theorem box36647_11_gram49_run8_eq : (box36647_11_gram49_run0.bind (run row36647Orientation.signs 3 0x725474924051)) = box36647_11_gram49_run8 := by decide +kernel

private theorem box36647_11_gram49_run : box36647_11_gram48_left.bind (run row36647Orientation.signs 11 0x725474924051502186a492542154a465426595644251) = box36647_11_gram49_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x725474924051502186a492542154a465426595644251 box36647_11_gram49_run0_eq (box36647_11_gram49_run8_eq)

private def box36647_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram49_run8 0 0 4 6 (-161947168607979) false).map Grid.toRows)
private def box36647_11_gram49_left : Option (Grid 11) := box36647_11_gram49_leftRows.map Grid.ofRows
private theorem box36647_11_gram49_left_eq : splitChild? row36647Orientation.signs box36647_11_gram49_run8 0 0 4 6 (-161947168607979) false = box36647_11_gram49_left := by decide +kernel

private def box36647_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram49_run8 0 0 4 6 (-161947168607979) true).map Grid.toRows)
private def box36647_11_gram49_right : Option (Grid 11) := box36647_11_gram49_rightRows.map Grid.ofRows
private theorem box36647_11_gram49_right_eq : splitChild? row36647Orientation.signs box36647_11_gram49_run8 0 0 4 6 (-161947168607979) true = box36647_11_gram49_right := by decide +kernel

private def box36647_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram49_left.bind (run row36647Orientation.signs 8 0x721071547083807380727254708382738092874282a99864827374928742904182a986a4a9649864925472549154749282a6a4658694956472547492))).map Grid.toRows)
private def box36647_11_gram50_run0 : Option (Grid 11) := box36647_11_gram50_run0Rows.map Grid.ofRows
private theorem box36647_11_gram50_run0_eq : (box36647_11_gram49_left.bind (run row36647Orientation.signs 8 0x721071547083807380727254708382738092874282a99864827374928742904182a986a4a9649864925472549154749282a6a4658694956472547492)) = box36647_11_gram50_run0 := by decide +kernel

private def box36647_11_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram50_run0.bind (run row36647Orientation.signs 8 0x721071547083807380727254708382738092874282a99864827374928742904182a986a4a964986492547254))).map Grid.toRows)
private def box36647_11_gram50_run8 : Option (Grid 11) := box36647_11_gram50_run8Rows.map Grid.ofRows
private theorem box36647_11_gram50_run8_eq : (box36647_11_gram50_run0.bind (run row36647Orientation.signs 8 0x721071547083807380727254708382738092874282a99864827374928742904182a986a4a964986492547254)) = box36647_11_gram50_run8 := by decide +kernel

private def box36647_11_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram50_run8.bind (run row36647Orientation.signs 8 0x721071547083807380727254708382738092874282a9986482737492))).map Grid.toRows)
private def box36647_11_gram50_run16 : Option (Grid 11) := box36647_11_gram50_run16Rows.map Grid.ofRows
private theorem box36647_11_gram50_run16_eq : (box36647_11_gram50_run8.bind (run row36647Orientation.signs 8 0x721071547083807380727254708382738092874282a9986482737492)) = box36647_11_gram50_run16 := by decide +kernel

private def box36647_11_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram50_run16.bind (run row36647Orientation.signs 6 0x721071547083807380727254))).map Grid.toRows)
private def box36647_11_gram50_run24 : Option (Grid 11) := box36647_11_gram50_run24Rows.map Grid.ofRows
private theorem box36647_11_gram50_run24_eq : (box36647_11_gram50_run16.bind (run row36647Orientation.signs 6 0x721071547083807380727254)) = box36647_11_gram50_run24 := by decide +kernel

private theorem box36647_11_gram50_run : box36647_11_gram49_left.bind (run row36647Orientation.signs 30 0x721071547083807380727254708382738092874282a99864827374928742904182a986a4a9649864925472549154749282a6a4658694956472547492) = box36647_11_gram50_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x721071547083807380727254708382738092874282a99864827374928742904182a986a4a9649864925472549154749282a6a4658694956472547492 box36647_11_gram50_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x721071547083807380727254708382738092874282a99864827374928742904182a986a4a964986492547254 box36647_11_gram50_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x721071547083807380727254708382738092874282a9986482737492 box36647_11_gram50_run16_eq (box36647_11_gram50_run24_eq)))

def box36647_11_gram50 : Tree 11 := .close 30 0x721071547083807380727254708382738092874282a99864827374928742904182a986a4a9649864925472549154749282a6a4658694956472547492
private theorem box36647_11_gram50_checked : box36647_11_gram50.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram49_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram50_run (by decide +kernel)

private def box36647_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram49_right.bind (run row36647Orientation.signs 8 0x807380929072984287427021712082a99264725471542154708382737492809298428742904182a9749682a54265a9649864856492649164765472547492))).map Grid.toRows)
private def box36647_11_gram51_run0 : Option (Grid 11) := box36647_11_gram51_run0Rows.map Grid.ofRows
private theorem box36647_11_gram51_run0_eq : (box36647_11_gram49_right.bind (run row36647Orientation.signs 8 0x807380929072984287427021712082a99264725471542154708382737492809298428742904182a9749682a54265a9649864856492649164765472547492)) = box36647_11_gram51_run0 := by decide +kernel

private def box36647_11_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram51_run0.bind (run row36647Orientation.signs 8 0x807380929072984287427021712082a99264725471542154708382737492809298428742904182a9749682a54265))).map Grid.toRows)
private def box36647_11_gram51_run8 : Option (Grid 11) := box36647_11_gram51_run8Rows.map Grid.ofRows
private theorem box36647_11_gram51_run8_eq : (box36647_11_gram51_run0.bind (run row36647Orientation.signs 8 0x807380929072984287427021712082a99264725471542154708382737492809298428742904182a9749682a54265)) = box36647_11_gram51_run8 := by decide +kernel

private def box36647_11_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram51_run8.bind (run row36647Orientation.signs 8 0x807380929072984287427021712082a99264725471542154708382737492))).map Grid.toRows)
private def box36647_11_gram51_run16 : Option (Grid 11) := box36647_11_gram51_run16Rows.map Grid.ofRows
private theorem box36647_11_gram51_run16_eq : (box36647_11_gram51_run8.bind (run row36647Orientation.signs 8 0x807380929072984287427021712082a99264725471542154708382737492)) = box36647_11_gram51_run16 := by decide +kernel

private def box36647_11_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram51_run16.bind (run row36647Orientation.signs 7 0x8073809290729842874270217120))).map Grid.toRows)
private def box36647_11_gram51_run24 : Option (Grid 11) := box36647_11_gram51_run24Rows.map Grid.ofRows
private theorem box36647_11_gram51_run24_eq : (box36647_11_gram51_run16.bind (run row36647Orientation.signs 7 0x8073809290729842874270217120)) = box36647_11_gram51_run24 := by decide +kernel

private theorem box36647_11_gram51_run : box36647_11_gram49_right.bind (run row36647Orientation.signs 31 0x807380929072984287427021712082a99264725471542154708382737492809298428742904182a9749682a54265a9649864856492649164765472547492) = box36647_11_gram51_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x807380929072984287427021712082a99264725471542154708382737492809298428742904182a9749682a54265a9649864856492649164765472547492 box36647_11_gram51_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x807380929072984287427021712082a99264725471542154708382737492809298428742904182a9749682a54265 box36647_11_gram51_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x807380929072984287427021712082a99264725471542154708382737492 box36647_11_gram51_run16_eq (box36647_11_gram51_run24_eq)))

def box36647_11_gram51 : Tree 11 := .close 31 0x807380929072984287427021712082a99264725471542154708382737492809298428742904182a9749682a54265a9649864856492649164765472547492
private theorem box36647_11_gram51_checked : box36647_11_gram51.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram49_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram51_run (by decide +kernel)

def box36647_11_gram49 : Tree 11 := .split 11 0x725474924051502186a492542154a465426595644251 4 6 (-161947168607979) box36647_11_gram50 box36647_11_gram51
private theorem box36647_11_gram49_checked : box36647_11_gram49.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram48_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram49_run box36647_11_gram49_left_eq box36647_11_gram49_right_eq box36647_11_gram50_checked box36647_11_gram51_checked

private def box36647_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram48_right.bind (run row36647Orientation.signs 8 0x7254749286a4925440515021a46542652165956461544251))).map Grid.toRows)
private def box36647_11_gram52_run0 : Option (Grid 11) := box36647_11_gram52_run0Rows.map Grid.ofRows
private theorem box36647_11_gram52_run0_eq : (box36647_11_gram48_right.bind (run row36647Orientation.signs 8 0x7254749286a4925440515021a46542652165956461544251)) = box36647_11_gram52_run0 := by decide +kernel

private def box36647_11_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram52_run0.bind (run row36647Orientation.signs 4 0x7254749286a49254))).map Grid.toRows)
private def box36647_11_gram52_run8 : Option (Grid 11) := box36647_11_gram52_run8Rows.map Grid.ofRows
private theorem box36647_11_gram52_run8_eq : (box36647_11_gram52_run0.bind (run row36647Orientation.signs 4 0x7254749286a49254)) = box36647_11_gram52_run8 := by decide +kernel

private theorem box36647_11_gram52_run : box36647_11_gram48_right.bind (run row36647Orientation.signs 12 0x7254749286a4925440515021a46542652165956461544251) = box36647_11_gram52_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x7254749286a4925440515021a46542652165956461544251 box36647_11_gram52_run0_eq (box36647_11_gram52_run8_eq)

private def box36647_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram52_run8 0 0 4 6 (-161947168607979) false).map Grid.toRows)
private def box36647_11_gram52_left : Option (Grid 11) := box36647_11_gram52_leftRows.map Grid.ofRows
private theorem box36647_11_gram52_left_eq : splitChild? row36647Orientation.signs box36647_11_gram52_run8 0 0 4 6 (-161947168607979) false = box36647_11_gram52_left := by decide +kernel

private def box36647_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram52_run8 0 0 4 6 (-161947168607979) true).map Grid.toRows)
private def box36647_11_gram52_right : Option (Grid 11) := box36647_11_gram52_rightRows.map Grid.ofRows
private theorem box36647_11_gram52_right_eq : splitChild? row36647Orientation.signs box36647_11_gram52_run8 0 0 4 6 (-161947168607979) true = box36647_11_gram52_right := by decide +kernel

private def box36647_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram52_left.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874282a998649264925482738742904182a982a68694a96498649564916472547492))).map Grid.toRows)
private def box36647_11_gram53_run0 : Option (Grid 11) := box36647_11_gram53_run0Rows.map Grid.ofRows
private theorem box36647_11_gram53_run0_eq : (box36647_11_gram52_left.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874282a998649264925482738742904182a982a68694a96498649564916472547492)) = box36647_11_gram53_run0 := by decide +kernel

private def box36647_11_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram53_run0.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874282a998649264925482738742904182a9))).map Grid.toRows)
private def box36647_11_gram53_run8 : Option (Grid 11) := box36647_11_gram53_run8Rows.map Grid.ofRows
private theorem box36647_11_gram53_run8_eq : (box36647_11_gram53_run0.bind (run row36647Orientation.signs 8 0x7210725471547083749280929842874282a998649264925482738742904182a9)) = box36647_11_gram53_run8 := by decide +kernel

private def box36647_11_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram53_run8.bind (run row36647Orientation.signs 8 0x72107254715470837492809298428742))).map Grid.toRows)
private def box36647_11_gram53_run16 : Option (Grid 11) := box36647_11_gram53_run16Rows.map Grid.ofRows
private theorem box36647_11_gram53_run16_eq : (box36647_11_gram53_run8.bind (run row36647Orientation.signs 8 0x72107254715470837492809298428742)) = box36647_11_gram53_run16 := by decide +kernel

private theorem box36647_11_gram53_run : box36647_11_gram52_left.bind (run row36647Orientation.signs 24 0x7210725471547083749280929842874282a998649264925482738742904182a982a68694a96498649564916472547492) = box36647_11_gram53_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x7210725471547083749280929842874282a998649264925482738742904182a982a68694a96498649564916472547492 box36647_11_gram53_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x7210725471547083749280929842874282a998649264925482738742904182a9 box36647_11_gram53_run8_eq (box36647_11_gram53_run16_eq))

def box36647_11_gram53 : Tree 11 := .close 24 0x7210725471547083749280929842874282a998649264925482738742904182a982a68694a96498649564916472547492
private theorem box36647_11_gram53_checked : box36647_11_gram53.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram52_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram53_run (by decide +kernel)

private def box36647_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram52_right.bind (run row36647Orientation.signs 8 0x4075507470838073879274928092405298429041502182a982a5a26542652165a9649864856492649164725461547492a4626542))).map Grid.toRows)
private def box36647_11_gram54_run0 : Option (Grid 11) := box36647_11_gram54_run0Rows.map Grid.ofRows
private theorem box36647_11_gram54_run0_eq : (box36647_11_gram52_right.bind (run row36647Orientation.signs 8 0x4075507470838073879274928092405298429041502182a982a5a26542652165a9649864856492649164725461547492a4626542)) = box36647_11_gram54_run0 := by decide +kernel

private def box36647_11_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram54_run0.bind (run row36647Orientation.signs 8 0x4075507470838073879274928092405298429041502182a982a5a26542652165a9649864))).map Grid.toRows)
private def box36647_11_gram54_run8 : Option (Grid 11) := box36647_11_gram54_run8Rows.map Grid.ofRows
private theorem box36647_11_gram54_run8_eq : (box36647_11_gram54_run0.bind (run row36647Orientation.signs 8 0x4075507470838073879274928092405298429041502182a982a5a26542652165a9649864)) = box36647_11_gram54_run8 := by decide +kernel

private def box36647_11_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram54_run8.bind (run row36647Orientation.signs 8 0x4075507470838073879274928092405298429041))).map Grid.toRows)
private def box36647_11_gram54_run16 : Option (Grid 11) := box36647_11_gram54_run16Rows.map Grid.ofRows
private theorem box36647_11_gram54_run16_eq : (box36647_11_gram54_run8.bind (run row36647Orientation.signs 8 0x4075507470838073879274928092405298429041)) = box36647_11_gram54_run16 := by decide +kernel

private def box36647_11_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram54_run16.bind (run row36647Orientation.signs 2 0x40755074))).map Grid.toRows)
private def box36647_11_gram54_run24 : Option (Grid 11) := box36647_11_gram54_run24Rows.map Grid.ofRows
private theorem box36647_11_gram54_run24_eq : (box36647_11_gram54_run16.bind (run row36647Orientation.signs 2 0x40755074)) = box36647_11_gram54_run24 := by decide +kernel

private theorem box36647_11_gram54_run : box36647_11_gram52_right.bind (run row36647Orientation.signs 26 0x4075507470838073879274928092405298429041502182a982a5a26542652165a9649864856492649164725461547492a4626542) = box36647_11_gram54_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x4075507470838073879274928092405298429041502182a982a5a26542652165a9649864856492649164725461547492a4626542 box36647_11_gram54_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x4075507470838073879274928092405298429041502182a982a5a26542652165a9649864 box36647_11_gram54_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x4075507470838073879274928092405298429041 box36647_11_gram54_run16_eq (box36647_11_gram54_run24_eq)))

def box36647_11_gram54 : Tree 11 := .close 26 0x4075507470838073879274928092405298429041502182a982a5a26542652165a9649864856492649164725461547492a4626542
private theorem box36647_11_gram54_checked : box36647_11_gram54.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram54_run (by decide +kernel)

def box36647_11_gram52 : Tree 11 := .split 12 0x7254749286a4925440515021a46542652165956461544251 4 6 (-161947168607979) box36647_11_gram53 box36647_11_gram54
private theorem box36647_11_gram52_checked : box36647_11_gram52.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram52_run box36647_11_gram52_left_eq box36647_11_gram52_right_eq box36647_11_gram53_checked box36647_11_gram54_checked

def box36647_11_gram48 : Tree 11 := .split 2 0xa4524265 4 5 (37184014893587) box36647_11_gram49 box36647_11_gram52
private theorem box36647_11_gram48_checked : box36647_11_gram48.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram48_run box36647_11_gram48_left_eq box36647_11_gram48_right_eq box36647_11_gram49_checked box36647_11_gram52_checked

def box36647_11_gram34 : Tree 11 := .split 7 0x4251216561546194915461529564 4 6 (-174423483979418) box36647_11_gram35 box36647_11_gram48
theorem box36647_11_gram34_checked : box36647_11_gram34.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram34_run box36647_11_gram34_left_eq box36647_11_gram34_right_eq box36647_11_gram35_checked box36647_11_gram48_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
