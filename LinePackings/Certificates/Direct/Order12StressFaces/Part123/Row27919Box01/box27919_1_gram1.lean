module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box01.Bounds

/-! # Gram checks for row 27919 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram0_left.bind (run row27919Orientation.signs 3 0xb286b7818271))).map Grid.toRows)
private def box27919_1_gram1_run0 : Option (Grid 12) := box27919_1_gram1_run0Rows.map Grid.ofRows
private theorem box27919_1_gram1_run0_eq : (box27919_1_gram0_left.bind (run row27919Orientation.signs 3 0xb286b7818271)) = box27919_1_gram1_run0 := by decide +kernel

private theorem box27919_1_gram1_run : box27919_1_gram0_left.bind (run row27919Orientation.signs 3 0xb286b7818271) = box27919_1_gram1_run0 :=
  box27919_1_gram1_run0_eq

private def box27919_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram1_run0 0 0 3 7 (82113814793138) false).map Grid.toRows)
private def box27919_1_gram1_left : Option (Grid 12) := box27919_1_gram1_leftRows.map Grid.ofRows
private theorem box27919_1_gram1_left_eq : splitChild? row27919Orientation.signs box27919_1_gram1_run0 0 0 3 7 (82113814793138) false = box27919_1_gram1_left := by decide +kernel

private def box27919_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram1_run0 0 0 3 7 (82113814793138) true).map Grid.toRows)
private def box27919_1_gram1_right : Option (Grid 12) := box27919_1_gram1_rightRows.map Grid.ofRows
private theorem box27919_1_gram1_right_eq : splitChild? row27919Orientation.signs box27919_1_gram1_run0 0 0 3 7 (82113814793138) true = box27919_1_gram1_right := by decide +kernel

private theorem box27919_1_gram2_run : box27919_1_gram1_left.bind (run row27919Orientation.signs 0 0x0) = box27919_1_gram1_left :=
  run_from_zero row27919Orientation.signs 0 box27919_1_gram1_left

private def box27919_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram1_left 0 0 1 7 (-157065249771695) false).map Grid.toRows)
private def box27919_1_gram2_left : Option (Grid 12) := box27919_1_gram2_leftRows.map Grid.ofRows
private theorem box27919_1_gram2_left_eq : splitChild? row27919Orientation.signs box27919_1_gram1_left 0 0 1 7 (-157065249771695) false = box27919_1_gram2_left := by decide +kernel

private def box27919_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram1_left 0 0 1 7 (-157065249771695) true).map Grid.toRows)
private def box27919_1_gram2_right : Option (Grid 12) := box27919_1_gram2_rightRows.map Grid.ofRows
private theorem box27919_1_gram2_right_eq : splitChild? row27919Orientation.signs box27919_1_gram1_left 0 0 1 7 (-157065249771695) true = box27919_1_gram2_right := by decide +kernel

private def box27919_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram2_left.bind (run row27919Orientation.signs 2 0x80628271))).map Grid.toRows)
private def box27919_1_gram3_run0 : Option (Grid 12) := box27919_1_gram3_run0Rows.map Grid.ofRows
private theorem box27919_1_gram3_run0_eq : (box27919_1_gram2_left.bind (run row27919Orientation.signs 2 0x80628271)) = box27919_1_gram3_run0 := by decide +kernel

private theorem box27919_1_gram3_run : box27919_1_gram2_left.bind (run row27919Orientation.signs 2 0x80628271) = box27919_1_gram3_run0 :=
  box27919_1_gram3_run0_eq

def box27919_1_gram3 : Tree 12 := .close 2 0x80628271
private theorem box27919_1_gram3_checked : box27919_1_gram3.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram3_run (by decide +kernel)

private def box27919_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram2_right.bind (run row27919Orientation.signs 1 0xb175))).map Grid.toRows)
private def box27919_1_gram4_run0 : Option (Grid 12) := box27919_1_gram4_run0Rows.map Grid.ofRows
private theorem box27919_1_gram4_run0_eq : (box27919_1_gram2_right.bind (run row27919Orientation.signs 1 0xb175)) = box27919_1_gram4_run0 := by decide +kernel

private theorem box27919_1_gram4_run : box27919_1_gram2_right.bind (run row27919Orientation.signs 1 0xb175) = box27919_1_gram4_run0 :=
  box27919_1_gram4_run0_eq

private def box27919_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram4_run0 0 0 3 7 (48397274511389) false).map Grid.toRows)
private def box27919_1_gram4_left : Option (Grid 12) := box27919_1_gram4_leftRows.map Grid.ofRows
private theorem box27919_1_gram4_left_eq : splitChild? row27919Orientation.signs box27919_1_gram4_run0 0 0 3 7 (48397274511389) false = box27919_1_gram4_left := by decide +kernel

private def box27919_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram4_run0 0 0 3 7 (48397274511389) true).map Grid.toRows)
private def box27919_1_gram4_right : Option (Grid 12) := box27919_1_gram4_rightRows.map Grid.ofRows
private theorem box27919_1_gram4_right_eq : splitChild? row27919Orientation.signs box27919_1_gram4_run0 0 0 3 7 (48397274511389) true = box27919_1_gram4_right := by decide +kernel

private theorem box27919_1_gram5_run : box27919_1_gram4_left.bind (run row27919Orientation.signs 0 0x0) = box27919_1_gram4_left :=
  run_from_zero row27919Orientation.signs 0 box27919_1_gram4_left

private def box27919_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram4_left 0 0 1 7 (-133334497181353) false).map Grid.toRows)
private def box27919_1_gram5_left : Option (Grid 12) := box27919_1_gram5_leftRows.map Grid.ofRows
private theorem box27919_1_gram5_left_eq : splitChild? row27919Orientation.signs box27919_1_gram4_left 0 0 1 7 (-133334497181353) false = box27919_1_gram5_left := by decide +kernel

private def box27919_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram4_left 0 0 1 7 (-133334497181353) true).map Grid.toRows)
private def box27919_1_gram5_right : Option (Grid 12) := box27919_1_gram5_rightRows.map Grid.ofRows
private theorem box27919_1_gram5_right_eq : splitChild? row27919Orientation.signs box27919_1_gram4_left 0 0 1 7 (-133334497181353) true = box27919_1_gram5_right := by decide +kernel

private def box27919_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram5_left.bind (run row27919Orientation.signs 27 0x4051321092b65273b281b0512130321050219450435021303210213032108541504121303210b1752173b781547182713271b7513210))).map Grid.toRows)
private def box27919_1_gram6_run0 : Option (Grid 12) := box27919_1_gram6_run0Rows.map Grid.ofRows
private theorem box27919_1_gram6_run0_eq : (box27919_1_gram5_left.bind (run row27919Orientation.signs 27 0x4051321092b65273b281b0512130321050219450435021303210213032108541504121303210b1752173b781547182713271b7513210)) = box27919_1_gram6_run0 := by decide +kernel

private theorem box27919_1_gram6_run : box27919_1_gram5_left.bind (run row27919Orientation.signs 27 0x4051321092b65273b281b0512130321050219450435021303210213032108541504121303210b1752173b781547182713271b7513210) = box27919_1_gram6_run0 :=
  box27919_1_gram6_run0_eq

private def box27919_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram6_run0 0 0 3 7 (31539004370514) false).map Grid.toRows)
private def box27919_1_gram6_left : Option (Grid 12) := box27919_1_gram6_leftRows.map Grid.ofRows
private theorem box27919_1_gram6_left_eq : splitChild? row27919Orientation.signs box27919_1_gram6_run0 0 0 3 7 (31539004370514) false = box27919_1_gram6_left := by decide +kernel

private def box27919_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram6_run0 0 0 3 7 (31539004370514) true).map Grid.toRows)
private def box27919_1_gram6_right : Option (Grid 12) := box27919_1_gram6_rightRows.map Grid.ofRows
private theorem box27919_1_gram6_right_eq : splitChild? row27919Orientation.signs box27919_1_gram6_run0 0 0 3 7 (31539004370514) true = box27919_1_gram6_right := by decide +kernel

private def box27919_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram6_left.bind (run row27919Orientation.signs 23 0xa2b1a54197409175a194527391739073975353415490945097409540917590735073975397404031975343717031))).map Grid.toRows)
private def box27919_1_gram7_run0 : Option (Grid 12) := box27919_1_gram7_run0Rows.map Grid.ofRows
private theorem box27919_1_gram7_run0_eq : (box27919_1_gram6_left.bind (run row27919Orientation.signs 23 0xa2b1a54197409175a194527391739073975353415490945097409540917590735073975397404031975343717031)) = box27919_1_gram7_run0 := by decide +kernel

private theorem box27919_1_gram7_run : box27919_1_gram6_left.bind (run row27919Orientation.signs 23 0xa2b1a54197409175a194527391739073975353415490945097409540917590735073975397404031975343717031) = box27919_1_gram7_run0 :=
  box27919_1_gram7_run0_eq

private def box27919_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram7_run0 0 0 1 7 (-145199873476524) false).map Grid.toRows)
private def box27919_1_gram7_left : Option (Grid 12) := box27919_1_gram7_leftRows.map Grid.ofRows
private theorem box27919_1_gram7_left_eq : splitChild? row27919Orientation.signs box27919_1_gram7_run0 0 0 1 7 (-145199873476524) false = box27919_1_gram7_left := by decide +kernel

private def box27919_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram7_run0 0 0 1 7 (-145199873476524) true).map Grid.toRows)
private def box27919_1_gram7_right : Option (Grid 12) := box27919_1_gram7_rightRows.map Grid.ofRows
private theorem box27919_1_gram7_right_eq : splitChild? row27919Orientation.signs box27919_1_gram7_run0 0 0 1 7 (-145199873476524) true = box27919_1_gram7_right := by decide +kernel

private def box27919_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram7_left.bind (run row27919Orientation.signs 26 0x9054907395b2b271927170514051b741504192315021b490947097404095b475b17591752173b0739073b352b7815471b7517031))).map Grid.toRows)
private def box27919_1_gram8_run0 : Option (Grid 12) := box27919_1_gram8_run0Rows.map Grid.ofRows
private theorem box27919_1_gram8_run0_eq : (box27919_1_gram7_left.bind (run row27919Orientation.signs 26 0x9054907395b2b271927170514051b741504192315021b490947097404095b475b17591752173b0739073b352b7815471b7517031)) = box27919_1_gram8_run0 := by decide +kernel

private theorem box27919_1_gram8_run : box27919_1_gram7_left.bind (run row27919Orientation.signs 26 0x9054907395b2b271927170514051b741504192315021b490947097404095b475b17591752173b0739073b352b7815471b7517031) = box27919_1_gram8_run0 :=
  box27919_1_gram8_run0_eq

def box27919_1_gram8 : Tree 12 := .close 26 0x9054907395b2b271927170514051b741504192315021b490947097404095b475b17591752173b0739073b352b7815471b7517031
private theorem box27919_1_gram8_checked : box27919_1_gram8.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram8_run (by decide +kernel)

private def box27919_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram7_right.bind (run row27919Orientation.signs 32 0x21a992b6b2a6a2959175a574a1749174a573527397539253a7915341ba2197409540a295a194a5735273917390735073975394539253a7915471537143717031))).map Grid.toRows)
private def box27919_1_gram9_run0 : Option (Grid 12) := box27919_1_gram9_run0Rows.map Grid.ofRows
private theorem box27919_1_gram9_run0_eq : (box27919_1_gram7_right.bind (run row27919Orientation.signs 32 0x21a992b6b2a6a2959175a574a1749174a573527397539253a7915341ba2197409540a295a194a5735273917390735073975394539253a7915471537143717031)) = box27919_1_gram9_run0 := by decide +kernel

private theorem box27919_1_gram9_run : box27919_1_gram7_right.bind (run row27919Orientation.signs 32 0x21a992b6b2a6a2959175a574a1749174a573527397539253a7915341ba2197409540a295a194a5735273917390735073975394539253a7915471537143717031) = box27919_1_gram9_run0 :=
  box27919_1_gram9_run0_eq

def box27919_1_gram9 : Tree 12 := .close 32 0x21a992b6b2a6a2959175a574a1749174a573527397539253a7915341ba2197409540a295a194a5735273917390735073975394539253a7915471537143717031
private theorem box27919_1_gram9_checked : box27919_1_gram9.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram9_run (by decide +kernel)

def box27919_1_gram7 : Tree 12 := .split 23 0xa2b1a54197409175a194527391739073975353415490945097409540917590735073975397404031975343717031 1 7 (-145199873476524) box27919_1_gram8 box27919_1_gram9
private theorem box27919_1_gram7_checked : box27919_1_gram7.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram7_run box27919_1_gram7_left_eq box27919_1_gram7_right_eq box27919_1_gram8_checked box27919_1_gram9_checked

private def box27919_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram6_right.bind (run row27919Orientation.signs 32 0x32966395926596a49673657397536453925365b2437263527632b2814251532154909450974095402130321063b964a952874375817585738273907350739653705365b2b3526352b28140514031b321532150215490945043509740954021306320321063b996b75287817585738273907350739753705376b265b2b3526052b281405140318521b3215321502194504350974021303210827352732173507397534371327170315321))).map Grid.toRows)
private def box27919_1_gram10_run0 : Option (Grid 12) := box27919_1_gram10_run0Rows.map Grid.ofRows
private theorem box27919_1_gram10_run0_eq : (box27919_1_gram6_right.bind (run row27919Orientation.signs 32 0x32966395926596a49673657397536453925365b2437263527632b2814251532154909450974095402130321063b964a952874375817585738273907350739653705365b2b3526352b28140514031b321532150215490945043509740954021306320321063b996b75287817585738273907350739753705376b265b2b3526052b281405140318521b3215321502194504350974021303210827352732173507397534371327170315321)) = box27919_1_gram10_run0 := by decide +kernel

private def box27919_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram10_run0.bind (run row27919Orientation.signs 32 0x32966395926596a49673657397536453925365b2437263527632b2814251532154909450974095402130321063b964a952874375817585738273907350739653705365b2b3526352b28140514031b321532150215490945043509740954021306320321063b996b75287))).map Grid.toRows)
private def box27919_1_gram10_run32 : Option (Grid 12) := box27919_1_gram10_run32Rows.map Grid.ofRows
private theorem box27919_1_gram10_run32_eq : (box27919_1_gram10_run0.bind (run row27919Orientation.signs 32 0x32966395926596a49673657397536453925365b2437263527632b2814251532154909450974095402130321063b964a952874375817585738273907350739653705365b2b3526352b28140514031b321532150215490945043509740954021306320321063b996b75287)) = box27919_1_gram10_run32 := by decide +kernel

private def box27919_1_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram10_run32.bind (run row27919Orientation.signs 21 0x32966395926596a49673657397536453925365b2437263527632b2814251532154909450974095402130))).map Grid.toRows)
private def box27919_1_gram10_run64 : Option (Grid 12) := box27919_1_gram10_run64Rows.map Grid.ofRows
private theorem box27919_1_gram10_run64_eq : (box27919_1_gram10_run32.bind (run row27919Orientation.signs 21 0x32966395926596a49673657397536453925365b2437263527632b2814251532154909450974095402130)) = box27919_1_gram10_run64 := by decide +kernel

private theorem box27919_1_gram10_run : box27919_1_gram6_right.bind (run row27919Orientation.signs 85 0x32966395926596a49673657397536453925365b2437263527632b2814251532154909450974095402130321063b964a952874375817585738273907350739653705365b2b3526352b28140514031b321532150215490945043509740954021306320321063b996b75287817585738273907350739753705376b265b2b3526052b281405140318521b3215321502194504350974021303210827352732173507397534371327170315321) = box27919_1_gram10_run64 :=
  run_from_eq row27919Orientation.signs 32 53 0x32966395926596a49673657397536453925365b2437263527632b2814251532154909450974095402130321063b964a952874375817585738273907350739653705365b2b3526352b28140514031b321532150215490945043509740954021306320321063b996b75287817585738273907350739753705376b265b2b3526052b281405140318521b3215321502194504350974021303210827352732173507397534371327170315321 box27919_1_gram10_run0_eq (run_from_eq row27919Orientation.signs 32 21 0x32966395926596a49673657397536453925365b2437263527632b2814251532154909450974095402130321063b964a952874375817585738273907350739653705365b2b3526352b28140514031b321532150215490945043509740954021306320321063b996b75287 box27919_1_gram10_run32_eq (box27919_1_gram10_run64_eq))

def box27919_1_gram10 : Tree 12 := .close 85 0x32966395926596a49673657397536453925365b2437263527632b2814251532154909450974095402130321063b964a952874375817585738273907350739653705365b2b3526352b28140514031b321532150215490945043509740954021306320321063b996b75287817585738273907350739753705376b265b2b3526052b281405140318521b3215321502194504350974021303210827352732173507397534371327170315321
private theorem box27919_1_gram10_checked : box27919_1_gram10.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram10_run (by decide +kernel)

def box27919_1_gram6 : Tree 12 := .split 27 0x4051321092b65273b281b0512130321050219450435021303210213032108541504121303210b1752173b781547182713271b7513210 3 7 (31539004370514) box27919_1_gram7 box27919_1_gram10
private theorem box27919_1_gram6_checked : box27919_1_gram6.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram6_run box27919_1_gram6_left_eq box27919_1_gram6_right_eq box27919_1_gram7_checked box27919_1_gram10_checked

private def box27919_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram5_right.bind (run row27919Orientation.signs 3 0x945043755471))).map Grid.toRows)
private def box27919_1_gram11_run0 : Option (Grid 12) := box27919_1_gram11_run0Rows.map Grid.ofRows
private theorem box27919_1_gram11_run0_eq : (box27919_1_gram5_right.bind (run row27919Orientation.signs 3 0x945043755471)) = box27919_1_gram11_run0 := by decide +kernel

private theorem box27919_1_gram11_run : box27919_1_gram5_right.bind (run row27919Orientation.signs 3 0x945043755471) = box27919_1_gram11_run0 :=
  box27919_1_gram11_run0_eq

private def box27919_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram11_run0 0 0 3 7 (31539004370514) false).map Grid.toRows)
private def box27919_1_gram11_left : Option (Grid 12) := box27919_1_gram11_leftRows.map Grid.ofRows
private theorem box27919_1_gram11_left_eq : splitChild? row27919Orientation.signs box27919_1_gram11_run0 0 0 3 7 (31539004370514) false = box27919_1_gram11_left := by decide +kernel

private def box27919_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram11_run0 0 0 3 7 (31539004370514) true).map Grid.toRows)
private def box27919_1_gram11_right : Option (Grid 12) := box27919_1_gram11_rightRows.map Grid.ofRows
private theorem box27919_1_gram11_right_eq : splitChild? row27919Orientation.signs box27919_1_gram11_run0 0 0 3 7 (31539004370514) true = box27919_1_gram11_right := by decide +kernel

private def box27919_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram11_left.bind (run row27919Orientation.signs 13 0x52739173975353414031974092b6437553413270945343717031))).map Grid.toRows)
private def box27919_1_gram12_run0 : Option (Grid 12) := box27919_1_gram12_run0Rows.map Grid.ofRows
private theorem box27919_1_gram12_run0_eq : (box27919_1_gram11_left.bind (run row27919Orientation.signs 13 0x52739173975353414031974092b6437553413270945343717031)) = box27919_1_gram12_run0 := by decide +kernel

private theorem box27919_1_gram12_run : box27919_1_gram11_left.bind (run row27919Orientation.signs 13 0x52739173975353414031974092b6437553413270945343717031) = box27919_1_gram12_run0 :=
  box27919_1_gram12_run0_eq

private def box27919_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram12_run0 0 0 1 7 (-121469120886182) false).map Grid.toRows)
private def box27919_1_gram12_left : Option (Grid 12) := box27919_1_gram12_leftRows.map Grid.ofRows
private theorem box27919_1_gram12_left_eq : splitChild? row27919Orientation.signs box27919_1_gram12_run0 0 0 1 7 (-121469120886182) false = box27919_1_gram12_left := by decide +kernel

private def box27919_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram12_run0 0 0 1 7 (-121469120886182) true).map Grid.toRows)
private def box27919_1_gram12_right : Option (Grid 12) := box27919_1_gram12_rightRows.map Grid.ofRows
private theorem box27919_1_gram12_right_eq : splitChild? row27919Orientation.signs box27919_1_gram12_run0 0 0 1 7 (-121469120886182) true = box27919_1_gram12_right := by decide +kernel

private def box27919_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram12_left.bind (run row27919Orientation.signs 25 0x321021a932a5a395a295a574a274a1749174527391732173975392534253a79153413270a194917494539143547143717031))).map Grid.toRows)
private def box27919_1_gram13_run0 : Option (Grid 12) := box27919_1_gram13_run0Rows.map Grid.ofRows
private theorem box27919_1_gram13_run0_eq : (box27919_1_gram12_left.bind (run row27919Orientation.signs 25 0x321021a932a5a395a295a574a274a1749174527391732173975392534253a79153413270a194917494539143547143717031)) = box27919_1_gram13_run0 := by decide +kernel

private theorem box27919_1_gram13_run : box27919_1_gram12_left.bind (run row27919Orientation.signs 25 0x321021a932a5a395a295a574a274a1749174527391732173975392534253a79153413270a194917494539143547143717031) = box27919_1_gram13_run0 :=
  box27919_1_gram13_run0_eq

def box27919_1_gram13 : Tree 12 := .close 25 0x321021a932a5a395a295a574a274a1749174527391732173975392534253a79153413270a194917494539143547143717031
private theorem box27919_1_gram13_checked : box27919_1_gram13.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram13_run (by decide +kernel)

private def box27919_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram12_right.bind (run row27919Orientation.signs 23 0x21a992a5a295a574a174917452739173217397539253a791534132709740a1949073945391435471437170319740))).map Grid.toRows)
private def box27919_1_gram14_run0 : Option (Grid 12) := box27919_1_gram14_run0Rows.map Grid.ofRows
private theorem box27919_1_gram14_run0_eq : (box27919_1_gram12_right.bind (run row27919Orientation.signs 23 0x21a992a5a295a574a174917452739173217397539253a791534132709740a1949073945391435471437170319740)) = box27919_1_gram14_run0 := by decide +kernel

private theorem box27919_1_gram14_run : box27919_1_gram12_right.bind (run row27919Orientation.signs 23 0x21a992a5a295a574a174917452739173217397539253a791534132709740a1949073945391435471437170319740) = box27919_1_gram14_run0 :=
  box27919_1_gram14_run0_eq

def box27919_1_gram14 : Tree 12 := .close 23 0x21a992a5a295a574a174917452739173217397539253a791534132709740a1949073945391435471437170319740
private theorem box27919_1_gram14_checked : box27919_1_gram14.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram14_run (by decide +kernel)

def box27919_1_gram12 : Tree 12 := .split 13 0x52739173975353414031974092b6437553413270945343717031 1 7 (-121469120886182) box27919_1_gram13 box27919_1_gram14
private theorem box27919_1_gram12_checked : box27919_1_gram12.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram12_run box27919_1_gram12_left_eq box27919_1_gram12_right_eq box27919_1_gram13_checked box27919_1_gram14_checked

private def box27919_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram11_right.bind (run row27919Orientation.signs 12 0x917321739753403197403210437521735341945343717031))).map Grid.toRows)
private def box27919_1_gram15_run0 : Option (Grid 12) := box27919_1_gram15_run0Rows.map Grid.ofRows
private theorem box27919_1_gram15_run0_eq : (box27919_1_gram11_right.bind (run row27919Orientation.signs 12 0x917321739753403197403210437521735341945343717031)) = box27919_1_gram15_run0 := by decide +kernel

private theorem box27919_1_gram15_run : box27919_1_gram11_right.bind (run row27919Orientation.signs 12 0x917321739753403197403210437521735341945343717031) = box27919_1_gram15_run0 :=
  box27919_1_gram15_run0_eq

private def box27919_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram15_run0 0 0 1 7 (-121469120886182) false).map Grid.toRows)
private def box27919_1_gram15_left : Option (Grid 12) := box27919_1_gram15_leftRows.map Grid.ofRows
private theorem box27919_1_gram15_left_eq : splitChild? row27919Orientation.signs box27919_1_gram15_run0 0 0 1 7 (-121469120886182) false = box27919_1_gram15_left := by decide +kernel

private def box27919_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram15_run0 0 0 1 7 (-121469120886182) true).map Grid.toRows)
private def box27919_1_gram15_right : Option (Grid 12) := box27919_1_gram15_rightRows.map Grid.ofRows
private theorem box27919_1_gram15_right_eq : splitChild? row27919Orientation.signs box27919_1_gram15_run0 0 0 1 7 (-121469120886182) true = box27919_1_gram15_right := by decide +kernel

private def box27919_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram15_left.bind (run row27919Orientation.signs 32 0x321021a9a2b692b6b2a6a2959175a574a174527391739253ba21a790974095402130321092b6a094a17452739073a253a0626052a791b281a231974021303210a3959175a19452739173907397539453a543a54153415041a03140315021974021303210b175a394a194217390739453b781547143718271327170313210))).map Grid.toRows)
private def box27919_1_gram16_run0 : Option (Grid 12) := box27919_1_gram16_run0Rows.map Grid.ofRows
private theorem box27919_1_gram16_run0_eq : (box27919_1_gram15_left.bind (run row27919Orientation.signs 32 0x321021a9a2b692b6b2a6a2959175a574a174527391739253ba21a790974095402130321092b6a094a17452739073a253a0626052a791b281a231974021303210a3959175a19452739173907397539453a543a54153415041a03140315021974021303210b175a394a194217390739453b781547143718271327170313210)) = box27919_1_gram16_run0 := by decide +kernel

private def box27919_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram16_run0.bind (run row27919Orientation.signs 31 0x321021a9a2b692b6b2a6a2959175a574a174527391739253ba21a790974095402130321092b6a094a17452739073a253a0626052a791b281a23197402130))).map Grid.toRows)
private def box27919_1_gram16_run32 : Option (Grid 12) := box27919_1_gram16_run32Rows.map Grid.ofRows
private theorem box27919_1_gram16_run32_eq : (box27919_1_gram16_run0.bind (run row27919Orientation.signs 31 0x321021a9a2b692b6b2a6a2959175a574a174527391739253ba21a790974095402130321092b6a094a17452739073a253a0626052a791b281a23197402130)) = box27919_1_gram16_run32 := by decide +kernel

private theorem box27919_1_gram16_run : box27919_1_gram15_left.bind (run row27919Orientation.signs 63 0x321021a9a2b692b6b2a6a2959175a574a174527391739253ba21a790974095402130321092b6a094a17452739073a253a0626052a791b281a231974021303210a3959175a19452739173907397539453a543a54153415041a03140315021974021303210b175a394a194217390739453b781547143718271327170313210) = box27919_1_gram16_run32 :=
  run_from_eq row27919Orientation.signs 32 31 0x321021a9a2b692b6b2a6a2959175a574a174527391739253ba21a790974095402130321092b6a094a17452739073a253a0626052a791b281a231974021303210a3959175a19452739173907397539453a543a54153415041a03140315021974021303210b175a394a194217390739453b781547143718271327170313210 box27919_1_gram16_run0_eq (box27919_1_gram16_run32_eq)

def box27919_1_gram16 : Tree 12 := .close 63 0x321021a9a2b692b6b2a6a2959175a574a174527391739253ba21a790974095402130321092b6a094a17452739073a253a0626052a791b281a231974021303210a3959175a19452739173907397539453a543a54153415041a03140315021974021303210b175a394a194217390739453b781547143718271327170313210
private theorem box27919_1_gram16_checked : box27919_1_gram16.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram16_run (by decide +kernel)

private def box27919_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram15_right.bind (run row27919Orientation.signs 31 0x321021a992a532a5a395a574a174527391739753a2539253a5325341a731974032a5a3954375a574a1745273a79153413270a19494539143547143717031))).map Grid.toRows)
private def box27919_1_gram17_run0 : Option (Grid 12) := box27919_1_gram17_run0Rows.map Grid.ofRows
private theorem box27919_1_gram17_run0_eq : (box27919_1_gram15_right.bind (run row27919Orientation.signs 31 0x321021a992a532a5a395a574a174527391739753a2539253a5325341a731974032a5a3954375a574a1745273a79153413270a19494539143547143717031)) = box27919_1_gram17_run0 := by decide +kernel

private theorem box27919_1_gram17_run : box27919_1_gram15_right.bind (run row27919Orientation.signs 31 0x321021a992a532a5a395a574a174527391739753a2539253a5325341a731974032a5a3954375a574a1745273a79153413270a19494539143547143717031) = box27919_1_gram17_run0 :=
  box27919_1_gram17_run0_eq

def box27919_1_gram17 : Tree 12 := .close 31 0x321021a992a532a5a395a574a174527391739753a2539253a5325341a731974032a5a3954375a574a1745273a79153413270a19494539143547143717031
private theorem box27919_1_gram17_checked : box27919_1_gram17.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram17_run (by decide +kernel)

def box27919_1_gram15 : Tree 12 := .split 12 0x917321739753403197403210437521735341945343717031 1 7 (-121469120886182) box27919_1_gram16 box27919_1_gram17
private theorem box27919_1_gram15_checked : box27919_1_gram15.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram15_run box27919_1_gram15_left_eq box27919_1_gram15_right_eq box27919_1_gram16_checked box27919_1_gram17_checked

def box27919_1_gram11 : Tree 12 := .split 3 0x945043755471 3 7 (31539004370514) box27919_1_gram12 box27919_1_gram15
private theorem box27919_1_gram11_checked : box27919_1_gram11.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram11_run box27919_1_gram11_left_eq box27919_1_gram11_right_eq box27919_1_gram12_checked box27919_1_gram15_checked

def box27919_1_gram5 : Tree 12 := .split 0 0x0 1 7 (-133334497181353) box27919_1_gram6 box27919_1_gram11
private theorem box27919_1_gram5_checked : box27919_1_gram5.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram5_run box27919_1_gram5_left_eq box27919_1_gram5_right_eq box27919_1_gram6_checked box27919_1_gram11_checked

private def box27919_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram4_right.bind (run row27919Orientation.signs 11 0x85215321502182732130321021303210213032103271))).map Grid.toRows)
private def box27919_1_gram18_run0 : Option (Grid 12) := box27919_1_gram18_run0Rows.map Grid.ofRows
private theorem box27919_1_gram18_run0_eq : (box27919_1_gram4_right.bind (run row27919Orientation.signs 11 0x85215321502182732130321021303210213032103271)) = box27919_1_gram18_run0 := by decide +kernel

private theorem box27919_1_gram18_run : box27919_1_gram4_right.bind (run row27919Orientation.signs 11 0x85215321502182732130321021303210213032103271) = box27919_1_gram18_run0 :=
  box27919_1_gram18_run0_eq

private def box27919_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram18_run0 0 0 1 7 (-133334497181353) false).map Grid.toRows)
private def box27919_1_gram18_left : Option (Grid 12) := box27919_1_gram18_leftRows.map Grid.ofRows
private theorem box27919_1_gram18_left_eq : splitChild? row27919Orientation.signs box27919_1_gram18_run0 0 0 1 7 (-133334497181353) false = box27919_1_gram18_left := by decide +kernel

private def box27919_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram18_run0 0 0 1 7 (-133334497181353) true).map Grid.toRows)
private def box27919_1_gram18_right : Option (Grid 12) := box27919_1_gram18_rightRows.map Grid.ofRows
private theorem box27919_1_gram18_right_eq : splitChild? row27919Orientation.signs box27919_1_gram18_run0 0 0 1 7 (-133334497181353) true = box27919_1_gram18_right := by decide +kernel

private def box27919_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram18_left.bind (run row27919Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27919_1_gram19_run0 : Option (Grid 12) := box27919_1_gram19_run0Rows.map Grid.ofRows
private theorem box27919_1_gram19_run0_eq : (box27919_1_gram18_left.bind (run row27919Orientation.signs 2 0x31203271)) = box27919_1_gram19_run0 := by decide +kernel

private theorem box27919_1_gram19_run : box27919_1_gram18_left.bind (run row27919Orientation.signs 2 0x31203271) = box27919_1_gram19_run0 :=
  box27919_1_gram19_run0_eq

def box27919_1_gram19 : Tree 12 := .close 2 0x31203271
private theorem box27919_1_gram19_checked : box27919_1_gram19.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram19_run (by decide +kernel)

private def box27919_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram18_right.bind (run row27919Orientation.signs 3 0x978343505471))).map Grid.toRows)
private def box27919_1_gram20_run0 : Option (Grid 12) := box27919_1_gram20_run0Rows.map Grid.ofRows
private theorem box27919_1_gram20_run0_eq : (box27919_1_gram18_right.bind (run row27919Orientation.signs 3 0x978343505471)) = box27919_1_gram20_run0 := by decide +kernel

private theorem box27919_1_gram20_run : box27919_1_gram18_right.bind (run row27919Orientation.signs 3 0x978343505471) = box27919_1_gram20_run0 :=
  box27919_1_gram20_run0_eq

private def box27919_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram20_run0 0 0 3 7 (65255544652263) false).map Grid.toRows)
private def box27919_1_gram20_left : Option (Grid 12) := box27919_1_gram20_leftRows.map Grid.ofRows
private theorem box27919_1_gram20_left_eq : splitChild? row27919Orientation.signs box27919_1_gram20_run0 0 0 3 7 (65255544652263) false = box27919_1_gram20_left := by decide +kernel

private def box27919_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram20_run0 0 0 3 7 (65255544652263) true).map Grid.toRows)
private def box27919_1_gram20_right : Option (Grid 12) := box27919_1_gram20_rightRows.map Grid.ofRows
private theorem box27919_1_gram20_right_eq : splitChild? row27919Orientation.signs box27919_1_gram20_run0 0 0 3 7 (65255544652263) true = box27919_1_gram20_right := by decide +kernel

private def box27919_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram20_left.bind (run row27919Orientation.signs 6 0x857353215287857353215273))).map Grid.toRows)
private def box27919_1_gram21_run0 : Option (Grid 12) := box27919_1_gram21_run0Rows.map Grid.ofRows
private theorem box27919_1_gram21_run0_eq : (box27919_1_gram20_left.bind (run row27919Orientation.signs 6 0x857353215287857353215273)) = box27919_1_gram21_run0 := by decide +kernel

private theorem box27919_1_gram21_run : box27919_1_gram20_left.bind (run row27919Orientation.signs 6 0x857353215287857353215273) = box27919_1_gram21_run0 :=
  box27919_1_gram21_run0_eq

private def box27919_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram21_run0 0 0 1 7 (-121469120886182) false).map Grid.toRows)
private def box27919_1_gram21_left : Option (Grid 12) := box27919_1_gram21_leftRows.map Grid.ofRows
private theorem box27919_1_gram21_left_eq : splitChild? row27919Orientation.signs box27919_1_gram21_run0 0 0 1 7 (-121469120886182) false = box27919_1_gram21_left := by decide +kernel

private def box27919_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram21_run0 0 0 1 7 (-121469120886182) true).map Grid.toRows)
private def box27919_1_gram21_right : Option (Grid 12) := box27919_1_gram21_rightRows.map Grid.ofRows
private theorem box27919_1_gram21_right_eq : splitChild? row27919Orientation.signs box27919_1_gram21_run0 0 0 1 7 (-121469120886182) true = box27919_1_gram21_right := by decide +kernel

private def box27919_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram21_left.bind (run row27919Orientation.signs 32 0xa054a56365b2a5926592b28153219670974021306320321063b9b3875287a395b785817592a46084968398738573827390739453a25392537053a54363524352b1527642b28142514051b3215321502198409740213063203210528784758175a394608485738273975394539053b281a541854140315321213032105287b175217380735073b78154714371827132717031))).map Grid.toRows)
private def box27919_1_gram22_run0 : Option (Grid 12) := box27919_1_gram22_run0Rows.map Grid.ofRows
private theorem box27919_1_gram22_run0_eq : (box27919_1_gram21_left.bind (run row27919Orientation.signs 32 0xa054a56365b2a5926592b28153219670974021306320321063b9b3875287a395b785817592a46084968398738573827390739453a25392537053a54363524352b1527642b28142514051b3215321502198409740213063203210528784758175a394608485738273975394539053b281a541854140315321213032105287b175217380735073b78154714371827132717031)) = box27919_1_gram22_run0 := by decide +kernel

private def box27919_1_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram22_run0.bind (run row27919Orientation.signs 32 0xa054a56365b2a5926592b28153219670974021306320321063b9b3875287a395b785817592a46084968398738573827390739453a25392537053a54363524352b1527642b28142514051b321532150219840))).map Grid.toRows)
private def box27919_1_gram22_run32 : Option (Grid 12) := box27919_1_gram22_run32Rows.map Grid.ofRows
private theorem box27919_1_gram22_run32_eq : (box27919_1_gram22_run0.bind (run row27919Orientation.signs 32 0xa054a56365b2a5926592b28153219670974021306320321063b9b3875287a395b785817592a46084968398738573827390739453a25392537053a54363524352b1527642b28142514051b321532150219840)) = box27919_1_gram22_run32 := by decide +kernel

private def box27919_1_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram22_run32.bind (run row27919Orientation.signs 9 0xa054a56365b2a5926592b281532196709740))).map Grid.toRows)
private def box27919_1_gram22_run64 : Option (Grid 12) := box27919_1_gram22_run64Rows.map Grid.ofRows
private theorem box27919_1_gram22_run64_eq : (box27919_1_gram22_run32.bind (run row27919Orientation.signs 9 0xa054a56365b2a5926592b281532196709740)) = box27919_1_gram22_run64 := by decide +kernel

private theorem box27919_1_gram22_run : box27919_1_gram21_left.bind (run row27919Orientation.signs 73 0xa054a56365b2a5926592b28153219670974021306320321063b9b3875287a395b785817592a46084968398738573827390739453a25392537053a54363524352b1527642b28142514051b3215321502198409740213063203210528784758175a394608485738273975394539053b281a541854140315321213032105287b175217380735073b78154714371827132717031) = box27919_1_gram22_run64 :=
  run_from_eq row27919Orientation.signs 32 41 0xa054a56365b2a5926592b28153219670974021306320321063b9b3875287a395b785817592a46084968398738573827390739453a25392537053a54363524352b1527642b28142514051b3215321502198409740213063203210528784758175a394608485738273975394539053b281a541854140315321213032105287b175217380735073b78154714371827132717031 box27919_1_gram22_run0_eq (run_from_eq row27919Orientation.signs 32 9 0xa054a56365b2a5926592b28153219670974021306320321063b9b3875287a395b785817592a46084968398738573827390739453a25392537053a54363524352b1527642b28142514051b321532150219840 box27919_1_gram22_run32_eq (box27919_1_gram22_run64_eq))

def box27919_1_gram22 : Tree 12 := .close 73 0xa054a56365b2a5926592b28153219670974021306320321063b9b3875287a395b785817592a46084968398738573827390739453a25392537053a54363524352b1527642b28142514051b3215321502198409740213063203210528784758175a394608485738273975394539053b281a541854140315321213032105287b175217380735073b78154714371827132717031
private theorem box27919_1_gram22_checked : box27919_1_gram22.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram22_run (by decide +kernel)

private def box27919_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram21_right.bind (run row27919Orientation.signs 32 0xa593a573a372a532a790a7409740a395a295a0959053a543a062a231a0315287a395a194608485739173507397539453a5438471a541854153414031a394a1949173817380739753945392535471537143717031))).map Grid.toRows)
private def box27919_1_gram23_run0 : Option (Grid 12) := box27919_1_gram23_run0Rows.map Grid.ofRows
private theorem box27919_1_gram23_run0_eq : (box27919_1_gram21_right.bind (run row27919Orientation.signs 32 0xa593a573a372a532a790a7409740a395a295a0959053a543a062a231a0315287a395a194608485739173507397539453a5438471a541854153414031a394a1949173817380739753945392535471537143717031)) = box27919_1_gram23_run0 := by decide +kernel

private def box27919_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram23_run0.bind (run row27919Orientation.signs 10 0xa593a573a372a532a790a7409740a395a295a095))).map Grid.toRows)
private def box27919_1_gram23_run32 : Option (Grid 12) := box27919_1_gram23_run32Rows.map Grid.ofRows
private theorem box27919_1_gram23_run32_eq : (box27919_1_gram23_run0.bind (run row27919Orientation.signs 10 0xa593a573a372a532a790a7409740a395a295a095)) = box27919_1_gram23_run32 := by decide +kernel

private theorem box27919_1_gram23_run : box27919_1_gram21_right.bind (run row27919Orientation.signs 42 0xa593a573a372a532a790a7409740a395a295a0959053a543a062a231a0315287a395a194608485739173507397539453a5438471a541854153414031a394a1949173817380739753945392535471537143717031) = box27919_1_gram23_run32 :=
  run_from_eq row27919Orientation.signs 32 10 0xa593a573a372a532a790a7409740a395a295a0959053a543a062a231a0315287a395a194608485739173507397539453a5438471a541854153414031a394a1949173817380739753945392535471537143717031 box27919_1_gram23_run0_eq (box27919_1_gram23_run32_eq)

def box27919_1_gram23 : Tree 12 := .close 42 0xa593a573a372a532a790a7409740a395a295a0959053a543a062a231a0315287a395a194608485739173507397539453a5438471a541854153414031a394a1949173817380739753945392535471537143717031
private theorem box27919_1_gram23_checked : box27919_1_gram23.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram23_run (by decide +kernel)

def box27919_1_gram21 : Tree 12 := .split 6 0x857353215287857353215273 1 7 (-121469120886182) box27919_1_gram22 box27919_1_gram23
private theorem box27919_1_gram21_checked : box27919_1_gram21.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram21_run box27919_1_gram21_left_eq box27919_1_gram21_right_eq box27919_1_gram22_checked box27919_1_gram23_checked

private def box27919_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram20_right.bind (run row27919Orientation.signs 32 0x91a4a1929132a2912130321092b6a1949653925365b29152b2815321945021306320321063b9b3875287b78560849683987385738273917350739753925390536352813285414031b321532150214350213063203210528760848573827350737032b2814031532150214350984021303210217380735073437132717031))).map Grid.toRows)
private def box27919_1_gram24_run0 : Option (Grid 12) := box27919_1_gram24_run0Rows.map Grid.ofRows
private theorem box27919_1_gram24_run0_eq : (box27919_1_gram20_right.bind (run row27919Orientation.signs 32 0x91a4a1929132a2912130321092b6a1949653925365b29152b2815321945021306320321063b9b3875287b78560849683987385738273917350739753925390536352813285414031b321532150214350213063203210528760848573827350737032b2814031532150214350984021303210217380735073437132717031)) = box27919_1_gram24_run0 := by decide +kernel

private def box27919_1_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram24_run0.bind (run row27919Orientation.signs 31 0x91a4a1929132a2912130321092b6a1949653925365b29152b2815321945021306320321063b9b3875287b785608496839873857382739173507397539253))).map Grid.toRows)
private def box27919_1_gram24_run32 : Option (Grid 12) := box27919_1_gram24_run32Rows.map Grid.ofRows
private theorem box27919_1_gram24_run32_eq : (box27919_1_gram24_run0.bind (run row27919Orientation.signs 31 0x91a4a1929132a2912130321092b6a1949653925365b29152b2815321945021306320321063b9b3875287b785608496839873857382739173507397539253)) = box27919_1_gram24_run32 := by decide +kernel

private theorem box27919_1_gram24_run : box27919_1_gram20_right.bind (run row27919Orientation.signs 63 0x91a4a1929132a2912130321092b6a1949653925365b29152b2815321945021306320321063b9b3875287b78560849683987385738273917350739753925390536352813285414031b321532150214350213063203210528760848573827350737032b2814031532150214350984021303210217380735073437132717031) = box27919_1_gram24_run32 :=
  run_from_eq row27919Orientation.signs 32 31 0x91a4a1929132a2912130321092b6a1949653925365b29152b2815321945021306320321063b9b3875287b78560849683987385738273917350739753925390536352813285414031b321532150214350213063203210528760848573827350737032b2814031532150214350984021303210217380735073437132717031 box27919_1_gram24_run0_eq (box27919_1_gram24_run32_eq)

def box27919_1_gram24 : Tree 12 := .close 63 0x91a4a1929132a2912130321092b6a1949653925365b29152b2815321945021306320321063b9b3875287b78560849683987385738273917350739753925390536352813285414031b321532150214350213063203210528760848573827350737032b2814031532150214350984021303210217380735073437132717031
private theorem box27919_1_gram24_checked : box27919_1_gram24.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram24_run (by decide +kernel)

def box27919_1_gram20 : Tree 12 := .split 3 0x978343505471 3 7 (65255544652263) box27919_1_gram21 box27919_1_gram24
private theorem box27919_1_gram20_checked : box27919_1_gram20.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram20_run box27919_1_gram20_left_eq box27919_1_gram20_right_eq box27919_1_gram21_checked box27919_1_gram24_checked

def box27919_1_gram18 : Tree 12 := .split 11 0x85215321502182732130321021303210213032103271 1 7 (-133334497181353) box27919_1_gram19 box27919_1_gram20
private theorem box27919_1_gram18_checked : box27919_1_gram18.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram18_run box27919_1_gram18_left_eq box27919_1_gram18_right_eq box27919_1_gram19_checked box27919_1_gram20_checked

def box27919_1_gram4 : Tree 12 := .split 1 0xb175 3 7 (48397274511389) box27919_1_gram5 box27919_1_gram18
private theorem box27919_1_gram4_checked : box27919_1_gram4.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram4_run box27919_1_gram4_left_eq box27919_1_gram4_right_eq box27919_1_gram5_checked box27919_1_gram18_checked

def box27919_1_gram2 : Tree 12 := .split 0 0x0 1 7 (-157065249771695) box27919_1_gram3 box27919_1_gram4
private theorem box27919_1_gram2_checked : box27919_1_gram2.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram2_run box27919_1_gram2_left_eq box27919_1_gram2_right_eq box27919_1_gram3_checked box27919_1_gram4_checked

private def box27919_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram1_right.bind (run row27919Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27919_1_gram25_run0 : Option (Grid 12) := box27919_1_gram25_run0Rows.map Grid.ofRows
private theorem box27919_1_gram25_run0_eq : (box27919_1_gram1_right.bind (run row27919Orientation.signs 2 0x31203271)) = box27919_1_gram25_run0 := by decide +kernel

private theorem box27919_1_gram25_run : box27919_1_gram1_right.bind (run row27919Orientation.signs 2 0x31203271) = box27919_1_gram25_run0 :=
  box27919_1_gram25_run0_eq

def box27919_1_gram25 : Tree 12 := .close 2 0x31203271
private theorem box27919_1_gram25_checked : box27919_1_gram25.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram25_run (by decide +kernel)

def box27919_1_gram1 : Tree 12 := .split 3 0xb286b7818271 3 7 (82113814793138) box27919_1_gram2 box27919_1_gram25
theorem box27919_1_gram1_checked : box27919_1_gram1.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram1_run box27919_1_gram1_left_eq box27919_1_gram1_right_eq box27919_1_gram2_checked box27919_1_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
