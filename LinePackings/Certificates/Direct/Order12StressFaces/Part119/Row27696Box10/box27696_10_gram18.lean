module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box10.Bounds

/-! # Gram checks for row 27696 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27696_10_gram18_run : box27696_10_gram6_right.bind (run row27696Orientation.signs 0 0x0) = box27696_10_gram6_right :=
  run_from_zero row27696Orientation.signs 0 box27696_10_gram6_right

private def box27696_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram6_right 0 0 7 11 (-89579794597210) false).map Grid.toRows)
private def box27696_10_gram18_left : Option (Grid 12) := box27696_10_gram18_leftRows.map Grid.ofRows
private theorem box27696_10_gram18_left_eq : splitChild? row27696Orientation.signs box27696_10_gram6_right 0 0 7 11 (-89579794597210) false = box27696_10_gram18_left := by decide +kernel

private def box27696_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram6_right 0 0 7 11 (-89579794597210) true).map Grid.toRows)
private def box27696_10_gram18_right : Option (Grid 12) := box27696_10_gram18_rightRows.map Grid.ofRows
private theorem box27696_10_gram18_right_eq : splitChild? row27696Orientation.signs box27696_10_gram6_right 0 0 7 11 (-89579794597210) true = box27696_10_gram18_right := by decide +kernel

private def box27696_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram18_left.bind (run row27696Orientation.signs 5 0x6185b36585baa8b7b576))).map Grid.toRows)
private def box27696_10_gram19_run0 : Option (Grid 12) := box27696_10_gram19_run0Rows.map Grid.ofRows
private theorem box27696_10_gram19_run0_eq : (box27696_10_gram18_left.bind (run row27696Orientation.signs 5 0x6185b36585baa8b7b576)) = box27696_10_gram19_run0 := by decide +kernel

private theorem box27696_10_gram19_run : box27696_10_gram18_left.bind (run row27696Orientation.signs 5 0x6185b36585baa8b7b576) = box27696_10_gram19_run0 :=
  box27696_10_gram19_run0_eq

private def box27696_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram19_run0 0 0 6 7 (79587028225076) false).map Grid.toRows)
private def box27696_10_gram19_left : Option (Grid 12) := box27696_10_gram19_leftRows.map Grid.ofRows
private theorem box27696_10_gram19_left_eq : splitChild? row27696Orientation.signs box27696_10_gram19_run0 0 0 6 7 (79587028225076) false = box27696_10_gram19_left := by decide +kernel

private def box27696_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram19_run0 0 0 6 7 (79587028225076) true).map Grid.toRows)
private def box27696_10_gram19_right : Option (Grid 12) := box27696_10_gram19_rightRows.map Grid.ofRows
private theorem box27696_10_gram19_right_eq : splitChild? row27696Orientation.signs box27696_10_gram19_run0 0 0 6 7 (79587028225076) true = box27696_10_gram19_right := by decide +kernel

private def box27696_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram19_left.bind (run row27696Orientation.signs 8 0x826121303210213075baa68773863276))).map Grid.toRows)
private def box27696_10_gram20_run0 : Option (Grid 12) := box27696_10_gram20_run0Rows.map Grid.ofRows
private theorem box27696_10_gram20_run0_eq : (box27696_10_gram19_left.bind (run row27696Orientation.signs 8 0x826121303210213075baa68773863276)) = box27696_10_gram20_run0 := by decide +kernel

private theorem box27696_10_gram20_run : box27696_10_gram19_left.bind (run row27696Orientation.signs 8 0x826121303210213075baa68773863276) = box27696_10_gram20_run0 :=
  box27696_10_gram20_run0_eq

private def box27696_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram20_run0 0 0 7 11 (-100260431962562) false).map Grid.toRows)
private def box27696_10_gram20_left : Option (Grid 12) := box27696_10_gram20_leftRows.map Grid.ofRows
private theorem box27696_10_gram20_left_eq : splitChild? row27696Orientation.signs box27696_10_gram20_run0 0 0 7 11 (-100260431962562) false = box27696_10_gram20_left := by decide +kernel

private def box27696_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram20_run0 0 0 7 11 (-100260431962562) true).map Grid.toRows)
private def box27696_10_gram20_right : Option (Grid 12) := box27696_10_gram20_rightRows.map Grid.ofRows
private theorem box27696_10_gram20_right_eq : splitChild? row27696Orientation.signs box27696_10_gram20_run0 0 0 7 11 (-100260431962562) true = box27696_10_gram20_right := by decide +kernel

private def box27696_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram20_left.bind (run row27696Orientation.signs 32 0x7532327132505230213075ba53a932a973b832a8b398528792a6b596b396a9869586a38698a5a895a3956375719495a3a6738563a95398539753a65386539153503175ba85a963a953a973b8b3a8b587a287a9b695b698a6a3869186b5768276a3956185637550739853a6537062603185ba75ba73b8b398a6b782b7a687b58795b6a386b57698a585639853a653826185ba75baa3b8a8b786b7b576b376))).map Grid.toRows)
private def box27696_10_gram21_run0 : Option (Grid 12) := box27696_10_gram21_run0Rows.map Grid.ofRows
private theorem box27696_10_gram21_run0_eq : (box27696_10_gram20_left.bind (run row27696Orientation.signs 32 0x7532327132505230213075ba53a932a973b832a8b398528792a6b596b396a9869586a38698a5a895a3956375719495a3a6738563a95398539753a65386539153503175ba85a963a953a973b8b3a8b587a287a9b695b698a6a3869186b5768276a3956185637550739853a6537062603185ba75ba73b8b398a6b782b7a687b58795b6a386b57698a585639853a653826185ba75baa3b8a8b786b7b576b376)) = box27696_10_gram21_run0 := by decide +kernel

private def box27696_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram21_run0.bind (run row27696Orientation.signs 32 0x7532327132505230213075ba53a932a973b832a8b398528792a6b596b396a9869586a38698a5a895a3956375719495a3a6738563a95398539753a65386539153503175ba85a963a953a973b8b3a8b587a287a9b695b698a6a3869186b576))).map Grid.toRows)
private def box27696_10_gram21_run32 : Option (Grid 12) := box27696_10_gram21_run32Rows.map Grid.ofRows
private theorem box27696_10_gram21_run32_eq : (box27696_10_gram21_run0.bind (run row27696Orientation.signs 32 0x7532327132505230213075ba53a932a973b832a8b398528792a6b596b396a9869586a38698a5a895a3956375719495a3a6738563a95398539753a65386539153503175ba85a963a953a973b8b3a8b587a287a9b695b698a6a3869186b576)) = box27696_10_gram21_run32 := by decide +kernel

private def box27696_10_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram21_run32.bind (run row27696Orientation.signs 15 0x7532327132505230213075ba53a932a973b832a8b398528792a6b596b396))).map Grid.toRows)
private def box27696_10_gram21_run64 : Option (Grid 12) := box27696_10_gram21_run64Rows.map Grid.ofRows
private theorem box27696_10_gram21_run64_eq : (box27696_10_gram21_run32.bind (run row27696Orientation.signs 15 0x7532327132505230213075ba53a932a973b832a8b398528792a6b596b396)) = box27696_10_gram21_run64 := by decide +kernel

private theorem box27696_10_gram21_run : box27696_10_gram20_left.bind (run row27696Orientation.signs 79 0x7532327132505230213075ba53a932a973b832a8b398528792a6b596b396a9869586a38698a5a895a3956375719495a3a6738563a95398539753a65386539153503175ba85a963a953a973b8b3a8b587a287a9b695b698a6a3869186b5768276a3956185637550739853a6537062603185ba75ba73b8b398a6b782b7a687b58795b6a386b57698a585639853a653826185ba75baa3b8a8b786b7b576b376) = box27696_10_gram21_run64 :=
  run_from_eq row27696Orientation.signs 32 47 0x7532327132505230213075ba53a932a973b832a8b398528792a6b596b396a9869586a38698a5a895a3956375719495a3a6738563a95398539753a65386539153503175ba85a963a953a973b8b3a8b587a287a9b695b698a6a3869186b5768276a3956185637550739853a6537062603185ba75ba73b8b398a6b782b7a687b58795b6a386b57698a585639853a653826185ba75baa3b8a8b786b7b576b376 box27696_10_gram21_run0_eq (run_from_eq row27696Orientation.signs 32 15 0x7532327132505230213075ba53a932a973b832a8b398528792a6b596b396a9869586a38698a5a895a3956375719495a3a6738563a95398539753a65386539153503175ba85a963a953a973b8b3a8b587a287a9b695b698a6a3869186b576 box27696_10_gram21_run32_eq (box27696_10_gram21_run64_eq))

def box27696_10_gram21 : Tree 12 := .close 79 0x7532327132505230213075ba53a932a973b832a8b398528792a6b596b396a9869586a38698a5a895a3956375719495a3a6738563a95398539753a65386539153503175ba85a963a953a973b8b3a8b587a287a9b695b698a6a3869186b5768276a3956185637550739853a6537062603185ba75ba73b8b398a6b782b7a687b58795b6a386b57698a585639853a653826185ba75baa3b8a8b786b7b576b376
private theorem box27696_10_gram21_checked : box27696_10_gram21.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box27696_10_gram21_run (by decide +kernel)

private def box27696_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram20_right.bind (run row27696Orientation.signs 25 0x73b8b3a884a743a7a39550616031a4b7a287a9b695b6b5766185a65385ba75baa4b8a3b8a8b7a6b784b782b7b576b376b276))).map Grid.toRows)
private def box27696_10_gram22_run0 : Option (Grid 12) := box27696_10_gram22_run0Rows.map Grid.ofRows
private theorem box27696_10_gram22_run0_eq : (box27696_10_gram20_right.bind (run row27696Orientation.signs 25 0x73b8b3a884a743a7a39550616031a4b7a287a9b695b6b5766185a65385ba75baa4b8a3b8a8b7a6b784b782b7b576b376b276)) = box27696_10_gram22_run0 := by decide +kernel

private theorem box27696_10_gram22_run : box27696_10_gram20_right.bind (run row27696Orientation.signs 25 0x73b8b3a884a743a7a39550616031a4b7a287a9b695b6b5766185a65385ba75baa4b8a3b8a8b7a6b784b782b7b576b376b276) = box27696_10_gram22_run0 :=
  box27696_10_gram22_run0_eq

private def box27696_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram22_run0 0 0 6 7 (70571851921746) false).map Grid.toRows)
private def box27696_10_gram22_left : Option (Grid 12) := box27696_10_gram22_leftRows.map Grid.ofRows
private theorem box27696_10_gram22_left_eq : splitChild? row27696Orientation.signs box27696_10_gram22_run0 0 0 6 7 (70571851921746) false = box27696_10_gram22_left := by decide +kernel

private def box27696_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram22_run0 0 0 6 7 (70571851921746) true).map Grid.toRows)
private def box27696_10_gram22_right : Option (Grid 12) := box27696_10_gram22_rightRows.map Grid.ofRows
private theorem box27696_10_gram22_right_eq : splitChild? row27696Orientation.signs box27696_10_gram22_run0 0 0 6 7 (70571851921746) true = box27696_10_gram22_right := by decide +kernel

private def box27696_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram22_left.bind (run row27696Orientation.signs 32 0x819681767195618591757594719495849184618497548563756381639853548185a96498a9b6958654867386538671869876638591856185975485639853548185ba53a9a6b786b76497549797b695b6b5767563))).map Grid.toRows)
private def box27696_10_gram23_run0 : Option (Grid 12) := box27696_10_gram23_run0Rows.map Grid.ofRows
private theorem box27696_10_gram23_run0_eq : (box27696_10_gram22_left.bind (run row27696Orientation.signs 32 0x819681767195618591757594719495849184618497548563756381639853548185a96498a9b6958654867386538671869876638591856185975485639853548185ba53a9a6b786b76497549797b695b6b5767563)) = box27696_10_gram23_run0 := by decide +kernel

private def box27696_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram23_run0.bind (run row27696Orientation.signs 10 0x8196817671956185917575947194958491846184))).map Grid.toRows)
private def box27696_10_gram23_run32 : Option (Grid 12) := box27696_10_gram23_run32Rows.map Grid.ofRows
private theorem box27696_10_gram23_run32_eq : (box27696_10_gram23_run0.bind (run row27696Orientation.signs 10 0x8196817671956185917575947194958491846184)) = box27696_10_gram23_run32 := by decide +kernel

private theorem box27696_10_gram23_run : box27696_10_gram22_left.bind (run row27696Orientation.signs 42 0x819681767195618591757594719495849184618497548563756381639853548185a96498a9b6958654867386538671869876638591856185975485639853548185ba53a9a6b786b76497549797b695b6b5767563) = box27696_10_gram23_run32 :=
  run_from_eq row27696Orientation.signs 32 10 0x819681767195618591757594719495849184618497548563756381639853548185a96498a9b6958654867386538671869876638591856185975485639853548185ba53a9a6b786b76497549797b695b6b5767563 box27696_10_gram23_run0_eq (box27696_10_gram23_run32_eq)

def box27696_10_gram23 : Tree 12 := .close 42 0x819681767195618591757594719495849184618497548563756381639853548185a96498a9b6958654867386538671869876638591856185975485639853548185ba53a9a6b786b76497549797b695b6b5767563
private theorem box27696_10_gram23_checked : box27696_10_gram23.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box27696_10_gram23_run (by decide +kernel)

private def box27696_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram22_right.bind (run row27696Orientation.signs 32 0x321032a992762176a3956185617471648163647271624231327097402130321085a932a973b8b3a8649843a795b67386b576a39543956385618570949853a9b27062548140312130321085ba75ba43a795b6738653869876b576927643956083856354818051213085ba75ba86b797b695b6b576b2763276))).map Grid.toRows)
private def box27696_10_gram24_run0 : Option (Grid 12) := box27696_10_gram24_run0Rows.map Grid.ofRows
private theorem box27696_10_gram24_run0_eq : (box27696_10_gram22_right.bind (run row27696Orientation.signs 32 0x321032a992762176a3956185617471648163647271624231327097402130321085a932a973b8b3a8649843a795b67386b576a39543956385618570949853a9b27062548140312130321085ba75ba43a795b6738653869876b576927643956083856354818051213085ba75ba86b797b695b6b576b2763276)) = box27696_10_gram24_run0 := by decide +kernel

private def box27696_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram24_run0.bind (run row27696Orientation.signs 28 0x321032a992762176a3956185617471648163647271624231327097402130321085a932a973b8b3a8649843a795b67386b576a39543956385))).map Grid.toRows)
private def box27696_10_gram24_run32 : Option (Grid 12) := box27696_10_gram24_run32Rows.map Grid.ofRows
private theorem box27696_10_gram24_run32_eq : (box27696_10_gram24_run0.bind (run row27696Orientation.signs 28 0x321032a992762176a3956185617471648163647271624231327097402130321085a932a973b8b3a8649843a795b67386b576a39543956385)) = box27696_10_gram24_run32 := by decide +kernel

private theorem box27696_10_gram24_run : box27696_10_gram22_right.bind (run row27696Orientation.signs 60 0x321032a992762176a3956185617471648163647271624231327097402130321085a932a973b8b3a8649843a795b67386b576a39543956385618570949853a9b27062548140312130321085ba75ba43a795b6738653869876b576927643956083856354818051213085ba75ba86b797b695b6b576b2763276) = box27696_10_gram24_run32 :=
  run_from_eq row27696Orientation.signs 32 28 0x321032a992762176a3956185617471648163647271624231327097402130321085a932a973b8b3a8649843a795b67386b576a39543956385618570949853a9b27062548140312130321085ba75ba43a795b6738653869876b576927643956083856354818051213085ba75ba86b797b695b6b576b2763276 box27696_10_gram24_run0_eq (box27696_10_gram24_run32_eq)

def box27696_10_gram24 : Tree 12 := .close 60 0x321032a992762176a3956185617471648163647271624231327097402130321085a932a973b8b3a8649843a795b67386b576a39543956385618570949853a9b27062548140312130321085ba75ba43a795b6738653869876b576927643956083856354818051213085ba75ba86b797b695b6b576b2763276
private theorem box27696_10_gram24_checked : box27696_10_gram24.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box27696_10_gram24_run (by decide +kernel)

def box27696_10_gram22 : Tree 12 := .split 25 0x73b8b3a884a743a7a39550616031a4b7a287a9b695b6b5766185a65385ba75baa4b8a3b8a8b7a6b784b782b7b576b376b276 6 7 (70571851921746) box27696_10_gram23 box27696_10_gram24
private theorem box27696_10_gram22_checked : box27696_10_gram22.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box27696_10_gram22_run box27696_10_gram22_left_eq box27696_10_gram22_right_eq box27696_10_gram23_checked box27696_10_gram24_checked

def box27696_10_gram20 : Tree 12 := .split 8 0x826121303210213075baa68773863276 7 11 (-100260431962562) box27696_10_gram21 box27696_10_gram22
private theorem box27696_10_gram20_checked : box27696_10_gram20.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box27696_10_gram20_run box27696_10_gram20_left_eq box27696_10_gram20_right_eq box27696_10_gram21_checked box27696_10_gram22_checked

private def box27696_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram19_right.bind (run row27696Orientation.signs 11 0x8261213032105296927632767385213075ba97b6b576))).map Grid.toRows)
private def box27696_10_gram25_run0 : Option (Grid 12) := box27696_10_gram25_run0Rows.map Grid.ofRows
private theorem box27696_10_gram25_run0_eq : (box27696_10_gram19_right.bind (run row27696Orientation.signs 11 0x8261213032105296927632767385213075ba97b6b576)) = box27696_10_gram25_run0 := by decide +kernel

private theorem box27696_10_gram25_run : box27696_10_gram19_right.bind (run row27696Orientation.signs 11 0x8261213032105296927632767385213075ba97b6b576) = box27696_10_gram25_run0 :=
  box27696_10_gram25_run0_eq

private def box27696_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram25_run0 0 0 7 11 (-100260431962562) false).map Grid.toRows)
private def box27696_10_gram25_left : Option (Grid 12) := box27696_10_gram25_leftRows.map Grid.ofRows
private theorem box27696_10_gram25_left_eq : splitChild? row27696Orientation.signs box27696_10_gram25_run0 0 0 7 11 (-100260431962562) false = box27696_10_gram25_left := by decide +kernel

private def box27696_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram25_run0 0 0 7 11 (-100260431962562) true).map Grid.toRows)
private def box27696_10_gram25_right : Option (Grid 12) := box27696_10_gram25_rightRows.map Grid.ofRows
private theorem box27696_10_gram25_right_eq : splitChild? row27696Orientation.signs box27696_10_gram25_run0 0 0 7 11 (-100260431962562) true = box27696_10_gram25_right := by decide +kernel

private def box27696_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram25_left.bind (run row27696Orientation.signs 32 0xa683a6538653a352325152312130321085a963a932a9a2875287a9869586a3869276a395638582a3a68395738563a95398539753a653325153212130321086b963b985a963a932a973b8b3a8a287a3869276a39563859875a95398539753213086b932b985a982a9a3b873b8a698b398a287a386538692765276a69597859875985385ba75baa3b8a8b7a6b782b797b695b6b576))).map Grid.toRows)
private def box27696_10_gram26_run0 : Option (Grid 12) := box27696_10_gram26_run0Rows.map Grid.ofRows
private theorem box27696_10_gram26_run0_eq : (box27696_10_gram25_left.bind (run row27696Orientation.signs 32 0xa683a6538653a352325152312130321085a963a932a9a2875287a9869586a3869276a395638582a3a68395738563a95398539753a653325153212130321086b963b985a963a932a973b8b3a8a287a3869276a39563859875a95398539753213086b932b985a982a9a3b873b8a698b398a287a386538692765276a69597859875985385ba75baa3b8a8b7a6b782b797b695b6b576)) = box27696_10_gram26_run0 := by decide +kernel

private def box27696_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram26_run0.bind (run row27696Orientation.signs 32 0xa683a6538653a352325152312130321085a963a932a9a2875287a9869586a3869276a395638582a3a68395738563a95398539753a653325153212130321086b963b985a963a932a973b8b3a8a287a3869276a395))).map Grid.toRows)
private def box27696_10_gram26_run32 : Option (Grid 12) := box27696_10_gram26_run32Rows.map Grid.ofRows
private theorem box27696_10_gram26_run32_eq : (box27696_10_gram26_run0.bind (run row27696Orientation.signs 32 0xa683a6538653a352325152312130321085a963a932a9a2875287a9869586a3869276a395638582a3a68395738563a95398539753a653325153212130321086b963b985a963a932a973b8b3a8a287a3869276a395)) = box27696_10_gram26_run32 := by decide +kernel

private def box27696_10_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram26_run32.bind (run row27696Orientation.signs 10 0xa683a6538653a352325152312130321085a963a9))).map Grid.toRows)
private def box27696_10_gram26_run64 : Option (Grid 12) := box27696_10_gram26_run64Rows.map Grid.ofRows
private theorem box27696_10_gram26_run64_eq : (box27696_10_gram26_run32.bind (run row27696Orientation.signs 10 0xa683a6538653a352325152312130321085a963a9)) = box27696_10_gram26_run64 := by decide +kernel

private theorem box27696_10_gram26_run : box27696_10_gram25_left.bind (run row27696Orientation.signs 74 0xa683a6538653a352325152312130321085a963a932a9a2875287a9869586a3869276a395638582a3a68395738563a95398539753a653325153212130321086b963b985a963a932a973b8b3a8a287a3869276a39563859875a95398539753213086b932b985a982a9a3b873b8a698b398a287a386538692765276a69597859875985385ba75baa3b8a8b7a6b782b797b695b6b576) = box27696_10_gram26_run64 :=
  run_from_eq row27696Orientation.signs 32 42 0xa683a6538653a352325152312130321085a963a932a9a2875287a9869586a3869276a395638582a3a68395738563a95398539753a653325153212130321086b963b985a963a932a973b8b3a8a287a3869276a39563859875a95398539753213086b932b985a982a9a3b873b8a698b398a287a386538692765276a69597859875985385ba75baa3b8a8b7a6b782b797b695b6b576 box27696_10_gram26_run0_eq (run_from_eq row27696Orientation.signs 32 10 0xa683a6538653a352325152312130321085a963a932a9a2875287a9869586a3869276a395638582a3a68395738563a95398539753a653325153212130321086b963b985a963a932a973b8b3a8a287a3869276a395 box27696_10_gram26_run32_eq (box27696_10_gram26_run64_eq))

def box27696_10_gram26 : Tree 12 := .close 74 0xa683a6538653a352325152312130321085a963a932a9a2875287a9869586a3869276a395638582a3a68395738563a95398539753a653325153212130321086b963b985a963a932a973b8b3a8a287a3869276a39563859875a95398539753213086b932b985a982a9a3b873b8a698b398a287a386538692765276a69597859875985385ba75baa3b8a8b7a6b782b797b695b6b576
private theorem box27696_10_gram26_checked : box27696_10_gram26.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box27696_10_gram26_run (by decide +kernel)

private def box27696_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram25_right.bind (run row27696Orientation.signs 17 0x321021303210213032102130a3b8b3a7a2873276a3957385618585baa3b8a8b782b7))).map Grid.toRows)
private def box27696_10_gram27_run0 : Option (Grid 12) := box27696_10_gram27_run0Rows.map Grid.ofRows
private theorem box27696_10_gram27_run0_eq : (box27696_10_gram25_right.bind (run row27696Orientation.signs 17 0x321021303210213032102130a3b8b3a7a2873276a3957385618585baa3b8a8b782b7)) = box27696_10_gram27_run0 := by decide +kernel

private theorem box27696_10_gram27_run : box27696_10_gram25_right.bind (run row27696Orientation.signs 17 0x321021303210213032102130a3b8b3a7a2873276a3957385618585baa3b8a8b782b7) = box27696_10_gram27_run0 :=
  box27696_10_gram27_run0_eq

private def box27696_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram27_run0 0 0 6 7 (88602204528406) false).map Grid.toRows)
private def box27696_10_gram27_left : Option (Grid 12) := box27696_10_gram27_leftRows.map Grid.ofRows
private theorem box27696_10_gram27_left_eq : splitChild? row27696Orientation.signs box27696_10_gram27_run0 0 0 6 7 (88602204528406) false = box27696_10_gram27_left := by decide +kernel

private def box27696_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram27_run0 0 0 6 7 (88602204528406) true).map Grid.toRows)
private def box27696_10_gram27_right : Option (Grid 12) := box27696_10_gram27_rightRows.map Grid.ofRows
private theorem box27696_10_gram27_right_eq : splitChild? row27696Orientation.signs box27696_10_gram27_run0 0 0 6 7 (88602204528406) true = box27696_10_gram27_right := by decide +kernel

private def box27696_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram27_left.bind (run row27696Orientation.signs 32 0x312032a921b7b187b296b196927661a5a19571949174975492a35493a193819398539153a9b2a192756271624391547132519531523153212130321032a995b6b576a39561757194917492a39153a9b27162325153212130321075ba32a9a28795b6a386b57692765276b17691a5a3956185a175a9b27162213085ba75baa6b786b782b797b695b6b576b27692763276a673))).map Grid.toRows)
private def box27696_10_gram28_run0 : Option (Grid 12) := box27696_10_gram28_run0Rows.map Grid.ofRows
private theorem box27696_10_gram28_run0_eq : (box27696_10_gram27_left.bind (run row27696Orientation.signs 32 0x312032a921b7b187b296b196927661a5a19571949174975492a35493a193819398539153a9b2a192756271624391547132519531523153212130321032a995b6b576a39561757194917492a39153a9b27162325153212130321075ba32a9a28795b6a386b57692765276b17691a5a3956185a175a9b27162213085ba75baa6b786b782b797b695b6b576b27692763276a673)) = box27696_10_gram28_run0 := by decide +kernel

private def box27696_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram28_run0.bind (run row27696Orientation.signs 32 0x312032a921b7b187b296b196927661a5a19571949174975492a35493a193819398539153a9b2a192756271624391547132519531523153212130321032a995b6b576a39561757194917492a39153a9b27162))).map Grid.toRows)
private def box27696_10_gram28_run32 : Option (Grid 12) := box27696_10_gram28_run32Rows.map Grid.ofRows
private theorem box27696_10_gram28_run32_eq : (box27696_10_gram28_run0.bind (run row27696Orientation.signs 32 0x312032a921b7b187b296b196927661a5a19571949174975492a35493a193819398539153a9b2a192756271624391547132519531523153212130321032a995b6b576a39561757194917492a39153a9b27162)) = box27696_10_gram28_run32 := by decide +kernel

private def box27696_10_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram28_run32.bind (run row27696Orientation.signs 9 0x312032a921b7b187b296b196927661a5a195))).map Grid.toRows)
private def box27696_10_gram28_run64 : Option (Grid 12) := box27696_10_gram28_run64Rows.map Grid.ofRows
private theorem box27696_10_gram28_run64_eq : (box27696_10_gram28_run32.bind (run row27696Orientation.signs 9 0x312032a921b7b187b296b196927661a5a195)) = box27696_10_gram28_run64 := by decide +kernel

private theorem box27696_10_gram28_run : box27696_10_gram27_left.bind (run row27696Orientation.signs 73 0x312032a921b7b187b296b196927661a5a19571949174975492a35493a193819398539153a9b2a192756271624391547132519531523153212130321032a995b6b576a39561757194917492a39153a9b27162325153212130321075ba32a9a28795b6a386b57692765276b17691a5a3956185a175a9b27162213085ba75baa6b786b782b797b695b6b576b27692763276a673) = box27696_10_gram28_run64 :=
  run_from_eq row27696Orientation.signs 32 41 0x312032a921b7b187b296b196927661a5a19571949174975492a35493a193819398539153a9b2a192756271624391547132519531523153212130321032a995b6b576a39561757194917492a39153a9b27162325153212130321075ba32a9a28795b6a386b57692765276b17691a5a3956185a175a9b27162213085ba75baa6b786b782b797b695b6b576b27692763276a673 box27696_10_gram28_run0_eq (run_from_eq row27696Orientation.signs 32 9 0x312032a921b7b187b296b196927661a5a19571949174975492a35493a193819398539153a9b2a192756271624391547132519531523153212130321032a995b6b576a39561757194917492a39153a9b27162 box27696_10_gram28_run32_eq (box27696_10_gram28_run64_eq))

def box27696_10_gram28 : Tree 12 := .close 73 0x312032a921b7b187b296b196927661a5a19571949174975492a35493a193819398539153a9b2a192756271624391547132519531523153212130321032a995b6b576a39561757194917492a39153a9b27162325153212130321075ba32a9a28795b6a386b57692765276b17691a5a3956185a175a9b27162213085ba75baa6b786b782b797b695b6b576b27692763276a673
private theorem box27696_10_gram28_checked : box27696_10_gram28.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box27696_10_gram28_run (by decide +kernel)

private def box27696_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram27_right.bind (run row27696Orientation.signs 32 0x321032b921b9b187b396b29692767194917492a3976391536372716273513251b32153212130321032a9a38692765276b176a39561757162213075ba32a9a6b7a68797b695b67186b576927691a5a1757162))).map Grid.toRows)
private def box27696_10_gram29_run0 : Option (Grid 12) := box27696_10_gram29_run0Rows.map Grid.ofRows
private theorem box27696_10_gram29_run0_eq : (box27696_10_gram27_right.bind (run row27696Orientation.signs 32 0x321032b921b9b187b396b29692767194917492a3976391536372716273513251b32153212130321032a9a38692765276b176a39561757162213075ba32a9a6b7a68797b695b67186b576927691a5a1757162)) = box27696_10_gram29_run0 := by decide +kernel

private def box27696_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram29_run0.bind (run row27696Orientation.signs 9 0x321032b921b9b187b396b296927671949174))).map Grid.toRows)
private def box27696_10_gram29_run32 : Option (Grid 12) := box27696_10_gram29_run32Rows.map Grid.ofRows
private theorem box27696_10_gram29_run32_eq : (box27696_10_gram29_run0.bind (run row27696Orientation.signs 9 0x321032b921b9b187b396b296927671949174)) = box27696_10_gram29_run32 := by decide +kernel

private theorem box27696_10_gram29_run : box27696_10_gram27_right.bind (run row27696Orientation.signs 41 0x321032b921b9b187b396b29692767194917492a3976391536372716273513251b32153212130321032a9a38692765276b176a39561757162213075ba32a9a6b7a68797b695b67186b576927691a5a1757162) = box27696_10_gram29_run32 :=
  run_from_eq row27696Orientation.signs 32 9 0x321032b921b9b187b396b29692767194917492a3976391536372716273513251b32153212130321032a9a38692765276b176a39561757162213075ba32a9a6b7a68797b695b67186b576927691a5a1757162 box27696_10_gram29_run0_eq (box27696_10_gram29_run32_eq)

def box27696_10_gram29 : Tree 12 := .close 41 0x321032b921b9b187b396b29692767194917492a3976391536372716273513251b32153212130321032a9a38692765276b176a39561757162213075ba32a9a6b7a68797b695b67186b576927691a5a1757162
private theorem box27696_10_gram29_checked : box27696_10_gram29.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box27696_10_gram29_run (by decide +kernel)

def box27696_10_gram27 : Tree 12 := .split 17 0x321021303210213032102130a3b8b3a7a2873276a3957385618585baa3b8a8b782b7 6 7 (88602204528406) box27696_10_gram28 box27696_10_gram29
private theorem box27696_10_gram27_checked : box27696_10_gram27.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box27696_10_gram27_run box27696_10_gram27_left_eq box27696_10_gram27_right_eq box27696_10_gram28_checked box27696_10_gram29_checked

def box27696_10_gram25 : Tree 12 := .split 11 0x8261213032105296927632767385213075ba97b6b576 7 11 (-100260431962562) box27696_10_gram26 box27696_10_gram27
private theorem box27696_10_gram25_checked : box27696_10_gram25.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box27696_10_gram25_run box27696_10_gram25_left_eq box27696_10_gram25_right_eq box27696_10_gram26_checked box27696_10_gram27_checked

def box27696_10_gram19 : Tree 12 := .split 5 0x6185b36585baa8b7b576 6 7 (79587028225076) box27696_10_gram20 box27696_10_gram25
private theorem box27696_10_gram19_checked : box27696_10_gram19.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box27696_10_gram19_run box27696_10_gram19_left_eq box27696_10_gram19_right_eq box27696_10_gram20_checked box27696_10_gram25_checked

private def box27696_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram18_right.bind (run row27696Orientation.signs 3 0xa395a3b8a8b7))).map Grid.toRows)
private def box27696_10_gram30_run0 : Option (Grid 12) := box27696_10_gram30_run0Rows.map Grid.ofRows
private theorem box27696_10_gram30_run0_eq : (box27696_10_gram18_right.bind (run row27696Orientation.signs 3 0xa395a3b8a8b7)) = box27696_10_gram30_run0 := by decide +kernel

private theorem box27696_10_gram30_run : box27696_10_gram18_right.bind (run row27696Orientation.signs 3 0xa395a3b8a8b7) = box27696_10_gram30_run0 :=
  box27696_10_gram30_run0_eq

private def box27696_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram30_run0 0 0 6 7 (79587028225076) false).map Grid.toRows)
private def box27696_10_gram30_left : Option (Grid 12) := box27696_10_gram30_leftRows.map Grid.ofRows
private theorem box27696_10_gram30_left_eq : splitChild? row27696Orientation.signs box27696_10_gram30_run0 0 0 6 7 (79587028225076) false = box27696_10_gram30_left := by decide +kernel

private def box27696_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram30_run0 0 0 6 7 (79587028225076) true).map Grid.toRows)
private def box27696_10_gram30_right : Option (Grid 12) := box27696_10_gram30_rightRows.map Grid.ofRows
private theorem box27696_10_gram30_right_eq : splitChild? row27696Orientation.signs box27696_10_gram30_run0 0 0 6 7 (79587028225076) true = box27696_10_gram30_right := by decide +kernel

private def box27696_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram30_left.bind (run row27696Orientation.signs 9 0xa4b2a28782b7709482ba42b7a68797b6b276))).map Grid.toRows)
private def box27696_10_gram31_run0 : Option (Grid 12) := box27696_10_gram31_run0Rows.map Grid.ofRows
private theorem box27696_10_gram31_run0_eq : (box27696_10_gram30_left.bind (run row27696Orientation.signs 9 0xa4b2a28782b7709482ba42b7a68797b6b276)) = box27696_10_gram31_run0 := by decide +kernel

private theorem box27696_10_gram31_run : box27696_10_gram30_left.bind (run row27696Orientation.signs 9 0xa4b2a28782b7709482ba42b7a68797b6b276) = box27696_10_gram31_run0 :=
  box27696_10_gram31_run0_eq

private def box27696_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram31_run0 0 0 7 11 (-78899157231858) false).map Grid.toRows)
private def box27696_10_gram31_left : Option (Grid 12) := box27696_10_gram31_leftRows.map Grid.ofRows
private theorem box27696_10_gram31_left_eq : splitChild? row27696Orientation.signs box27696_10_gram31_run0 0 0 7 11 (-78899157231858) false = box27696_10_gram31_left := by decide +kernel

private def box27696_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram31_run0 0 0 7 11 (-78899157231858) true).map Grid.toRows)
private def box27696_10_gram31_right : Option (Grid 12) := box27696_10_gram31_rightRows.map Grid.ofRows
private theorem box27696_10_gram31_right_eq : splitChild? row27696Orientation.signs box27696_10_gram31_run0 0 0 7 11 (-78899157231858) true = box27696_10_gram31_right := by decide +kernel

private def box27696_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram31_left.bind (run row27696Orientation.signs 32 0x70946083607270624031637043a77386709460836072706240316370a4b743a7738670946083607270624031b4906370a4b743a77386b07670946083b073607270624031b4906370a4b743a77386b376b07670946083b073607270624031b4906370a4b743a77386b07670946083b073607270624031b49063b9a4b743a77386b376b07670946083b07370624031b49063b9a4b743a77386b3766083b07370624031b49063b943a77386b376b0766083b0736072706263b9b3767094403185ba43a7b5a67386a365b0836083a6538072a3b8a8b7a6b786b7a4b782b7b576b376))).map Grid.toRows)
private def box27696_10_gram32_run0 : Option (Grid 12) := box27696_10_gram32_run0Rows.map Grid.ofRows
private theorem box27696_10_gram32_run0_eq : (box27696_10_gram31_left.bind (run row27696Orientation.signs 32 0x70946083607270624031637043a77386709460836072706240316370a4b743a7738670946083607270624031b4906370a4b743a77386b07670946083b073607270624031b4906370a4b743a77386b376b07670946083b073607270624031b4906370a4b743a77386b07670946083b073607270624031b49063b9a4b743a77386b376b07670946083b07370624031b49063b9a4b743a77386b3766083b07370624031b49063b943a77386b376b0766083b0736072706263b9b3767094403185ba43a7b5a67386a365b0836083a6538072a3b8a8b7a6b786b7a4b782b7b576b376)) = box27696_10_gram32_run0 := by decide +kernel

private def box27696_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram32_run0.bind (run row27696Orientation.signs 32 0x70946083607270624031637043a77386709460836072706240316370a4b743a7738670946083607270624031b4906370a4b743a77386b07670946083b073607270624031b4906370a4b743a77386b376b07670946083b073607270624031b4906370a4b743a77386b07670946083b073607270624031b49063b9a4b743a77386b376b07670946083b07370624031b49063b9a4b743a77386b3766083b0737062))).map Grid.toRows)
private def box27696_10_gram32_run32 : Option (Grid 12) := box27696_10_gram32_run32Rows.map Grid.ofRows
private theorem box27696_10_gram32_run32_eq : (box27696_10_gram32_run0.bind (run row27696Orientation.signs 32 0x70946083607270624031637043a77386709460836072706240316370a4b743a7738670946083607270624031b4906370a4b743a77386b07670946083b073607270624031b4906370a4b743a77386b376b07670946083b073607270624031b4906370a4b743a77386b07670946083b073607270624031b49063b9a4b743a77386b376b07670946083b07370624031b49063b9a4b743a77386b3766083b0737062)) = box27696_10_gram32_run32 := by decide +kernel

private def box27696_10_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram32_run32.bind (run row27696Orientation.signs 32 0x70946083607270624031637043a77386709460836072706240316370a4b743a7738670946083607270624031b4906370a4b743a77386b07670946083b073607270624031b4906370a4b743a77386b376b07670946083b073607270624031b490))).map Grid.toRows)
private def box27696_10_gram32_run64 : Option (Grid 12) := box27696_10_gram32_run64Rows.map Grid.ofRows
private theorem box27696_10_gram32_run64_eq : (box27696_10_gram32_run32.bind (run row27696Orientation.signs 32 0x70946083607270624031637043a77386709460836072706240316370a4b743a7738670946083607270624031b4906370a4b743a77386b07670946083b073607270624031b4906370a4b743a77386b376b07670946083b073607270624031b490)) = box27696_10_gram32_run64 := by decide +kernel

private def box27696_10_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram32_run64.bind (run row27696Orientation.signs 16 0x70946083607270624031637043a77386709460836072706240316370a4b743a7))).map Grid.toRows)
private def box27696_10_gram32_run96 : Option (Grid 12) := box27696_10_gram32_run96Rows.map Grid.ofRows
private theorem box27696_10_gram32_run96_eq : (box27696_10_gram32_run64.bind (run row27696Orientation.signs 16 0x70946083607270624031637043a77386709460836072706240316370a4b743a7)) = box27696_10_gram32_run96 := by decide +kernel

private theorem box27696_10_gram32_run : box27696_10_gram31_left.bind (run row27696Orientation.signs 112 0x70946083607270624031637043a77386709460836072706240316370a4b743a7738670946083607270624031b4906370a4b743a77386b07670946083b073607270624031b4906370a4b743a77386b376b07670946083b073607270624031b4906370a4b743a77386b07670946083b073607270624031b49063b9a4b743a77386b376b07670946083b07370624031b49063b9a4b743a77386b3766083b07370624031b49063b943a77386b376b0766083b0736072706263b9b3767094403185ba43a7b5a67386a365b0836083a6538072a3b8a8b7a6b786b7a4b782b7b576b376) = box27696_10_gram32_run96 :=
  run_from_eq row27696Orientation.signs 32 80 0x70946083607270624031637043a77386709460836072706240316370a4b743a7738670946083607270624031b4906370a4b743a77386b07670946083b073607270624031b4906370a4b743a77386b376b07670946083b073607270624031b4906370a4b743a77386b07670946083b073607270624031b49063b9a4b743a77386b376b07670946083b07370624031b49063b9a4b743a77386b3766083b07370624031b49063b943a77386b376b0766083b0736072706263b9b3767094403185ba43a7b5a67386a365b0836083a6538072a3b8a8b7a6b786b7a4b782b7b576b376 box27696_10_gram32_run0_eq (run_from_eq row27696Orientation.signs 32 48 0x70946083607270624031637043a77386709460836072706240316370a4b743a7738670946083607270624031b4906370a4b743a77386b07670946083b073607270624031b4906370a4b743a77386b376b07670946083b073607270624031b4906370a4b743a77386b07670946083b073607270624031b49063b9a4b743a77386b376b07670946083b07370624031b49063b9a4b743a77386b3766083b0737062 box27696_10_gram32_run32_eq (run_from_eq row27696Orientation.signs 32 16 0x70946083607270624031637043a77386709460836072706240316370a4b743a7738670946083607270624031b4906370a4b743a77386b07670946083b073607270624031b4906370a4b743a77386b376b07670946083b073607270624031b490 box27696_10_gram32_run64_eq (box27696_10_gram32_run96_eq)))

private def box27696_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram32_run96 0 0 6 7 (70571851921746) false).map Grid.toRows)
private def box27696_10_gram32_left : Option (Grid 12) := box27696_10_gram32_leftRows.map Grid.ofRows
private theorem box27696_10_gram32_left_eq : splitChild? row27696Orientation.signs box27696_10_gram32_run96 0 0 6 7 (70571851921746) false = box27696_10_gram32_left := by decide +kernel

private def box27696_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram32_run96 0 0 6 7 (70571851921746) true).map Grid.toRows)
private def box27696_10_gram32_right : Option (Grid 12) := box27696_10_gram32_rightRows.map Grid.ofRows
private theorem box27696_10_gram32_right_eq : splitChild? row27696Orientation.signs box27696_10_gram32_run96 0 0 6 7 (70571851921746) true = box27696_10_gram32_right := by decide +kernel

private def box27696_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram32_left.bind (run row27696Orientation.signs 15 0x106360726370618570946184907485ba86b784a7649797b6b57675a37563))).map Grid.toRows)
private def box27696_10_gram33_run0 : Option (Grid 12) := box27696_10_gram33_run0Rows.map Grid.ofRows
private theorem box27696_10_gram33_run0_eq : (box27696_10_gram32_left.bind (run row27696Orientation.signs 15 0x106360726370618570946184907485ba86b784a7649797b6b57675a37563)) = box27696_10_gram33_run0 := by decide +kernel

private theorem box27696_10_gram33_run : box27696_10_gram32_left.bind (run row27696Orientation.signs 15 0x106360726370618570946184907485ba86b784a7649797b6b57675a37563) = box27696_10_gram33_run0 :=
  box27696_10_gram33_run0_eq

def box27696_10_gram33 : Tree 12 := .close 15 0x106360726370618570946184907485ba86b784a7649797b6b57675a37563
private theorem box27696_10_gram33_checked : box27696_10_gram33.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box27696_10_gram33_run (by decide +kernel)

private def box27696_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram32_right.bind (run row27696Orientation.signs 12 0x106360726370763073866185607385637063607270626370))).map Grid.toRows)
private def box27696_10_gram34_run0 : Option (Grid 12) := box27696_10_gram34_run0Rows.map Grid.ofRows
private theorem box27696_10_gram34_run0_eq : (box27696_10_gram32_right.bind (run row27696Orientation.signs 12 0x106360726370763073866185607385637063607270626370)) = box27696_10_gram34_run0 := by decide +kernel

private theorem box27696_10_gram34_run : box27696_10_gram32_right.bind (run row27696Orientation.signs 12 0x106360726370763073866185607385637063607270626370) = box27696_10_gram34_run0 :=
  box27696_10_gram34_run0_eq

def box27696_10_gram34 : Tree 12 := .close 12 0x106360726370763073866185607385637063607270626370
private theorem box27696_10_gram34_checked : box27696_10_gram34.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box27696_10_gram34_run (by decide +kernel)

def box27696_10_gram32 : Tree 12 := .split 112 0x70946083607270624031637043a77386709460836072706240316370a4b743a7738670946083607270624031b4906370a4b743a77386b07670946083b073607270624031b4906370a4b743a77386b376b07670946083b073607270624031b4906370a4b743a77386b07670946083b073607270624031b49063b9a4b743a77386b376b07670946083b07370624031b49063b9a4b743a77386b3766083b07370624031b49063b943a77386b376b0766083b0736072706263b9b3767094403185ba43a7b5a67386a365b0836083a6538072a3b8a8b7a6b786b7a4b782b7b576b376 6 7 (70571851921746) box27696_10_gram33 box27696_10_gram34
private theorem box27696_10_gram32_checked : box27696_10_gram32.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box27696_10_gram32_run box27696_10_gram32_left_eq box27696_10_gram32_right_eq box27696_10_gram33_checked box27696_10_gram34_checked

private def box27696_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram31_right.bind (run row27696Orientation.signs 15 0x76306072706270946083403143a773868072a3b8a8b786b7a4b797b6b376))).map Grid.toRows)
private def box27696_10_gram35_run0 : Option (Grid 12) := box27696_10_gram35_run0Rows.map Grid.ofRows
private theorem box27696_10_gram35_run0_eq : (box27696_10_gram31_right.bind (run row27696Orientation.signs 15 0x76306072706270946083403143a773868072a3b8a8b786b7a4b797b6b376)) = box27696_10_gram35_run0 := by decide +kernel

private theorem box27696_10_gram35_run : box27696_10_gram31_right.bind (run row27696Orientation.signs 15 0x76306072706270946083403143a773868072a3b8a8b786b7a4b797b6b376) = box27696_10_gram35_run0 :=
  box27696_10_gram35_run0_eq

def box27696_10_gram35 : Tree 12 := .close 15 0x76306072706270946083403143a773868072a3b8a8b786b7a4b797b6b376
private theorem box27696_10_gram35_checked : box27696_10_gram35.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box27696_10_gram35_run (by decide +kernel)

def box27696_10_gram31 : Tree 12 := .split 9 0xa4b2a28782b7709482ba42b7a68797b6b276 7 11 (-78899157231858) box27696_10_gram32 box27696_10_gram35
private theorem box27696_10_gram31_checked : box27696_10_gram31.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box27696_10_gram31_run box27696_10_gram31_left_eq box27696_10_gram31_right_eq box27696_10_gram32_checked box27696_10_gram35_checked

private def box27696_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram30_right.bind (run row27696Orientation.signs 10 0xa4b2a28782b7738682ba86b742b7b39797b6b276))).map Grid.toRows)
private def box27696_10_gram36_run0 : Option (Grid 12) := box27696_10_gram36_run0Rows.map Grid.ofRows
private theorem box27696_10_gram36_run0_eq : (box27696_10_gram30_right.bind (run row27696Orientation.signs 10 0xa4b2a28782b7738682ba86b742b7b39797b6b276)) = box27696_10_gram36_run0 := by decide +kernel

private theorem box27696_10_gram36_run : box27696_10_gram30_right.bind (run row27696Orientation.signs 10 0xa4b2a28782b7738682ba86b742b7b39797b6b276) = box27696_10_gram36_run0 :=
  box27696_10_gram36_run0_eq

private def box27696_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram36_run0 0 0 7 11 (-78899157231858) false).map Grid.toRows)
private def box27696_10_gram36_left : Option (Grid 12) := box27696_10_gram36_leftRows.map Grid.ofRows
private theorem box27696_10_gram36_left_eq : splitChild? row27696Orientation.signs box27696_10_gram36_run0 0 0 7 11 (-78899157231858) false = box27696_10_gram36_left := by decide +kernel

private def box27696_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram36_run0 0 0 7 11 (-78899157231858) true).map Grid.toRows)
private def box27696_10_gram36_right : Option (Grid 12) := box27696_10_gram36_rightRows.map Grid.ofRows
private theorem box27696_10_gram36_right_eq : splitChild? row27696Orientation.signs box27696_10_gram36_run0 0 0 7 11 (-78899157231858) true = box27696_10_gram36_right := by decide +kernel

private def box27696_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram36_left.bind (run row27696Orientation.signs 25 0x321021303210213032102130321021303276a6b7a687a28773866185b18485ba75baa3b8a8b786b7a4b782b797b6b576b376))).map Grid.toRows)
private def box27696_10_gram37_run0 : Option (Grid 12) := box27696_10_gram37_run0Rows.map Grid.ofRows
private theorem box27696_10_gram37_run0_eq : (box27696_10_gram36_left.bind (run row27696Orientation.signs 25 0x321021303210213032102130321021303276a6b7a687a28773866185b18485ba75baa3b8a8b786b7a4b782b797b6b576b376)) = box27696_10_gram37_run0 := by decide +kernel

private theorem box27696_10_gram37_run : box27696_10_gram36_left.bind (run row27696Orientation.signs 25 0x321021303210213032102130321021303276a6b7a687a28773866185b18485ba75baa3b8a8b786b7a4b782b797b6b576b376) = box27696_10_gram37_run0 :=
  box27696_10_gram37_run0_eq

private def box27696_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram37_run0 0 0 6 7 (88602204528406) false).map Grid.toRows)
private def box27696_10_gram37_left : Option (Grid 12) := box27696_10_gram37_leftRows.map Grid.ofRows
private theorem box27696_10_gram37_left_eq : splitChild? row27696Orientation.signs box27696_10_gram37_run0 0 0 6 7 (88602204528406) false = box27696_10_gram37_left := by decide +kernel

private def box27696_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram37_run0 0 0 6 7 (88602204528406) true).map Grid.toRows)
private def box27696_10_gram37_right : Option (Grid 12) := box27696_10_gram37_rightRows.map Grid.ofRows
private theorem box27696_10_gram37_right_eq : splitChild? row27696Orientation.signs box27696_10_gram37_run0 0 0 6 7 (88602204528406) true = box27696_10_gram37_right := by decide +kernel

private def box27696_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram37_left.bind (run row27696Orientation.signs 31 0x917661a5a19571949174a193a9b2a1b2b19271622130321092763276b17691a561a5a395a1749174a9b271622130a6b797b695b67386b576b27692763276))).map Grid.toRows)
private def box27696_10_gram38_run0 : Option (Grid 12) := box27696_10_gram38_run0Rows.map Grid.ofRows
private theorem box27696_10_gram38_run0_eq : (box27696_10_gram37_left.bind (run row27696Orientation.signs 31 0x917661a5a19571949174a193a9b2a1b2b19271622130321092763276b17691a561a5a395a1749174a9b271622130a6b797b695b67386b576b27692763276)) = box27696_10_gram38_run0 := by decide +kernel

private theorem box27696_10_gram38_run : box27696_10_gram37_left.bind (run row27696Orientation.signs 31 0x917661a5a19571949174a193a9b2a1b2b19271622130321092763276b17691a561a5a395a1749174a9b271622130a6b797b695b67386b576b27692763276) = box27696_10_gram38_run0 :=
  box27696_10_gram38_run0_eq

def box27696_10_gram38 : Tree 12 := .close 31 0x917661a5a19571949174a193a9b2a1b2b19271622130321092763276b17691a561a5a395a1749174a9b271622130a6b797b695b67386b576b27692763276
private theorem box27696_10_gram38_checked : box27696_10_gram38.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box27696_10_gram38_run (by decide +kernel)

private def box27696_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram37_right.bind (run row27696Orientation.signs 32 0x71957194917491737162957173512130321032a97186927691a561a5a395a1749174a9b27162213075baa6b786b797b695b6b576b2769276327661a5a1747162))).map Grid.toRows)
private def box27696_10_gram39_run0 : Option (Grid 12) := box27696_10_gram39_run0Rows.map Grid.ofRows
private theorem box27696_10_gram39_run0_eq : (box27696_10_gram37_right.bind (run row27696Orientation.signs 32 0x71957194917491737162957173512130321032a97186927691a561a5a395a1749174a9b27162213075baa6b786b797b695b6b576b2769276327661a5a1747162)) = box27696_10_gram39_run0 := by decide +kernel

private theorem box27696_10_gram39_run : box27696_10_gram37_right.bind (run row27696Orientation.signs 32 0x71957194917491737162957173512130321032a97186927691a561a5a395a1749174a9b27162213075baa6b786b797b695b6b576b2769276327661a5a1747162) = box27696_10_gram39_run0 :=
  box27696_10_gram39_run0_eq

def box27696_10_gram39 : Tree 12 := .close 32 0x71957194917491737162957173512130321032a97186927691a561a5a395a1749174a9b27162213075baa6b786b797b695b6b576b2769276327661a5a1747162
private theorem box27696_10_gram39_checked : box27696_10_gram39.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box27696_10_gram39_run (by decide +kernel)

def box27696_10_gram37 : Tree 12 := .split 25 0x321021303210213032102130321021303276a6b7a687a28773866185b18485ba75baa3b8a8b786b7a4b782b797b6b576b376 6 7 (88602204528406) box27696_10_gram38 box27696_10_gram39
private theorem box27696_10_gram37_checked : box27696_10_gram37.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box27696_10_gram37_run box27696_10_gram37_left_eq box27696_10_gram37_right_eq box27696_10_gram38_checked box27696_10_gram39_checked

private def box27696_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram36_right.bind (run row27696Orientation.signs 23 0x7690974040b7b096b0769074b07360727062709460838072403143a773867094a3b8a8b786b7a4b782b797b6b376))).map Grid.toRows)
private def box27696_10_gram40_run0 : Option (Grid 12) := box27696_10_gram40_run0Rows.map Grid.ofRows
private theorem box27696_10_gram40_run0_eq : (box27696_10_gram36_right.bind (run row27696Orientation.signs 23 0x7690974040b7b096b0769074b07360727062709460838072403143a773867094a3b8a8b786b7a4b782b797b6b376)) = box27696_10_gram40_run0 := by decide +kernel

private theorem box27696_10_gram40_run : box27696_10_gram36_right.bind (run row27696Orientation.signs 23 0x7690974040b7b096b0769074b07360727062709460838072403143a773867094a3b8a8b786b7a4b782b797b6b376) = box27696_10_gram40_run0 :=
  box27696_10_gram40_run0_eq

def box27696_10_gram40 : Tree 12 := .close 23 0x7690974040b7b096b0769074b07360727062709460838072403143a773867094a3b8a8b786b7a4b782b797b6b376
private theorem box27696_10_gram40_checked : box27696_10_gram40.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box27696_10_gram40_run (by decide +kernel)

def box27696_10_gram36 : Tree 12 := .split 10 0xa4b2a28782b7738682ba86b742b7b39797b6b276 7 11 (-78899157231858) box27696_10_gram37 box27696_10_gram40
private theorem box27696_10_gram36_checked : box27696_10_gram36.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box27696_10_gram36_run box27696_10_gram36_left_eq box27696_10_gram36_right_eq box27696_10_gram37_checked box27696_10_gram40_checked

def box27696_10_gram30 : Tree 12 := .split 3 0xa395a3b8a8b7 6 7 (79587028225076) box27696_10_gram31 box27696_10_gram36
private theorem box27696_10_gram30_checked : box27696_10_gram30.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box27696_10_gram30_run box27696_10_gram30_left_eq box27696_10_gram30_right_eq box27696_10_gram31_checked box27696_10_gram36_checked

def box27696_10_gram18 : Tree 12 := .split 0 0x0 7 11 (-89579794597210) box27696_10_gram19 box27696_10_gram30
theorem box27696_10_gram18_checked : box27696_10_gram18.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box27696_10_gram18_run box27696_10_gram18_left_eq box27696_10_gram18_right_eq box27696_10_gram19_checked box27696_10_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
