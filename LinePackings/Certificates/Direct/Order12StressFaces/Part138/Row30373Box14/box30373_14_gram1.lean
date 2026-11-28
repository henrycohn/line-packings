module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box14.Bounds

/-! # Gram checks for row 30373 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram0_left.bind (run row30373Orientation.signs 1 0x7093))).map Grid.toRows)
private def box30373_14_gram1_run0 : Option (Grid 12) := box30373_14_gram1_run0Rows.map Grid.ofRows
private theorem box30373_14_gram1_run0_eq : (box30373_14_gram0_left.bind (run row30373Orientation.signs 1 0x7093)) = box30373_14_gram1_run0 := by decide +kernel

private theorem box30373_14_gram1_run : box30373_14_gram0_left.bind (run row30373Orientation.signs 1 0x7093) = box30373_14_gram1_run0 :=
  box30373_14_gram1_run0_eq

private def box30373_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram1_run0 0 0 0 5 (73679768550789) false).map Grid.toRows)
private def box30373_14_gram1_left : Option (Grid 12) := box30373_14_gram1_leftRows.map Grid.ofRows
private theorem box30373_14_gram1_left_eq : splitChild? row30373Orientation.signs box30373_14_gram1_run0 0 0 0 5 (73679768550789) false = box30373_14_gram1_left := by decide +kernel

private def box30373_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram1_run0 0 0 0 5 (73679768550789) true).map Grid.toRows)
private def box30373_14_gram1_right : Option (Grid 12) := box30373_14_gram1_rightRows.map Grid.ofRows
private theorem box30373_14_gram1_right_eq : splitChild? row30373Orientation.signs box30373_14_gram1_run0 0 0 0 5 (73679768550789) true = box30373_14_gram1_right := by decide +kernel

private def box30373_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram1_left.bind (run row30373Orientation.signs 2 0x72307053))).map Grid.toRows)
private def box30373_14_gram2_run0 : Option (Grid 12) := box30373_14_gram2_run0Rows.map Grid.ofRows
private theorem box30373_14_gram2_run0_eq : (box30373_14_gram1_left.bind (run row30373Orientation.signs 2 0x72307053)) = box30373_14_gram2_run0 := by decide +kernel

private theorem box30373_14_gram2_run : box30373_14_gram1_left.bind (run row30373Orientation.signs 2 0x72307053) = box30373_14_gram2_run0 :=
  box30373_14_gram2_run0_eq

def box30373_14_gram2 : Tree 12 := .close 2 0x72307053
private theorem box30373_14_gram2_checked : box30373_14_gram2.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram2_run (by decide +kernel)

private def box30373_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram1_right.bind (run row30373Orientation.signs 10 0x92b7b29721509230509395839870327090537053))).map Grid.toRows)
private def box30373_14_gram3_run0 : Option (Grid 12) := box30373_14_gram3_run0Rows.map Grid.ofRows
private theorem box30373_14_gram3_run0_eq : (box30373_14_gram1_right.bind (run row30373Orientation.signs 10 0x92b7b29721509230509395839870327090537053)) = box30373_14_gram3_run0 := by decide +kernel

private theorem box30373_14_gram3_run : box30373_14_gram1_right.bind (run row30373Orientation.signs 10 0x92b7b29721509230509395839870327090537053) = box30373_14_gram3_run0 :=
  box30373_14_gram3_run0_eq

private def box30373_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram3_run0 0 0 0 9 (102825238181339) false).map Grid.toRows)
private def box30373_14_gram3_left : Option (Grid 12) := box30373_14_gram3_leftRows.map Grid.ofRows
private theorem box30373_14_gram3_left_eq : splitChild? row30373Orientation.signs box30373_14_gram3_run0 0 0 0 9 (102825238181339) false = box30373_14_gram3_left := by decide +kernel

private def box30373_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram3_run0 0 0 0 9 (102825238181339) true).map Grid.toRows)
private def box30373_14_gram3_right : Option (Grid 12) := box30373_14_gram3_rightRows.map Grid.ofRows
private theorem box30373_14_gram3_right_eq : splitChild? row30373Orientation.signs box30373_14_gram3_run0 0 0 0 9 (102825238181339) true = box30373_14_gram3_right := by decide +kernel

private def box30373_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram3_left.bind (run row30373Orientation.signs 32 0x97539572975297329230723092b77295329570939783958398b0b780b0629532b297b09760b565b2b062b780b58092b7b29760b5b062b5809230321092b7b297b097728597839853825365b2b0629532923031208210321092b7b597b2979783807398536072925031502150953072307093509331909120))).map Grid.toRows)
private def box30373_14_gram4_run0 : Option (Grid 12) := box30373_14_gram4_run0Rows.map Grid.ofRows
private theorem box30373_14_gram4_run0_eq : (box30373_14_gram3_left.bind (run row30373Orientation.signs 32 0x97539572975297329230723092b77295329570939783958398b0b780b0629532b297b09760b565b2b062b780b58092b7b29760b5b062b5809230321092b7b297b097728597839853825365b2b0629532923031208210321092b7b597b2979783807398536072925031502150953072307093509331909120)) = box30373_14_gram4_run0 := by decide +kernel

private def box30373_14_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram4_run0.bind (run row30373Orientation.signs 28 0x97539572975297329230723092b77295329570939783958398b0b780b0629532b297b09760b565b2b062b780b58092b7b29760b5b062b580))).map Grid.toRows)
private def box30373_14_gram4_run32 : Option (Grid 12) := box30373_14_gram4_run32Rows.map Grid.ofRows
private theorem box30373_14_gram4_run32_eq : (box30373_14_gram4_run0.bind (run row30373Orientation.signs 28 0x97539572975297329230723092b77295329570939783958398b0b780b0629532b297b09760b565b2b062b780b58092b7b29760b5b062b580)) = box30373_14_gram4_run32 := by decide +kernel

private theorem box30373_14_gram4_run : box30373_14_gram3_left.bind (run row30373Orientation.signs 60 0x97539572975297329230723092b77295329570939783958398b0b780b0629532b297b09760b565b2b062b780b58092b7b29760b5b062b5809230321092b7b297b097728597839853825365b2b0629532923031208210321092b7b597b2979783807398536072925031502150953072307093509331909120) = box30373_14_gram4_run32 :=
  run_from_eq row30373Orientation.signs 32 28 0x97539572975297329230723092b77295329570939783958398b0b780b0629532b297b09760b565b2b062b780b58092b7b29760b5b062b5809230321092b7b297b097728597839853825365b2b0629532923031208210321092b7b597b2979783807398536072925031502150953072307093509331909120 box30373_14_gram4_run0_eq (box30373_14_gram4_run32_eq)

def box30373_14_gram4 : Tree 12 := .close 60 0x97539572975297329230723092b77295329570939783958398b0b780b0629532b297b09760b565b2b062b780b58092b7b29760b5b062b5809230321092b7b297b097728597839853825365b2b0629532923031208210321092b7b597b2979783807398536072925031502150953072307093509331909120
private theorem box30373_14_gram4_checked : box30373_14_gram4.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram4_run (by decide +kernel)

private def box30373_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram3_right.bind (run row30373Orientation.signs 1 0x9180))).map Grid.toRows)
private def box30373_14_gram5_run0 : Option (Grid 12) := box30373_14_gram5_run0Rows.map Grid.ofRows
private theorem box30373_14_gram5_run0_eq : (box30373_14_gram3_right.bind (run row30373Orientation.signs 1 0x9180)) = box30373_14_gram5_run0 := by decide +kernel

private theorem box30373_14_gram5_run : box30373_14_gram3_right.bind (run row30373Orientation.signs 1 0x9180) = box30373_14_gram5_run0 :=
  box30373_14_gram5_run0_eq

private def box30373_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram5_run0 0 0 0 5 (96019284225853) false).map Grid.toRows)
private def box30373_14_gram5_left : Option (Grid 12) := box30373_14_gram5_leftRows.map Grid.ofRows
private theorem box30373_14_gram5_left_eq : splitChild? row30373Orientation.signs box30373_14_gram5_run0 0 0 0 5 (96019284225853) false = box30373_14_gram5_left := by decide +kernel

private def box30373_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram5_run0 0 0 0 5 (96019284225853) true).map Grid.toRows)
private def box30373_14_gram5_right : Option (Grid 12) := box30373_14_gram5_rightRows.map Grid.ofRows
private theorem box30373_14_gram5_right_eq : splitChild? row30373Orientation.signs box30373_14_gram5_run0 0 0 0 5 (96019284225853) true = box30373_14_gram5_right := by decide +kernel

private def box30373_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram5_left.bind (run row30373Orientation.signs 24 0x84714051549072858073825340919230913071303120315060723152325082103210b197705331909150315021509530))).map Grid.toRows)
private def box30373_14_gram6_run0 : Option (Grid 12) := box30373_14_gram6_run0Rows.map Grid.ofRows
private theorem box30373_14_gram6_run0_eq : (box30373_14_gram5_left.bind (run row30373Orientation.signs 24 0x84714051549072858073825340919230913071303120315060723152325082103210b197705331909150315021509530)) = box30373_14_gram6_run0 := by decide +kernel

private theorem box30373_14_gram6_run : box30373_14_gram5_left.bind (run row30373Orientation.signs 24 0x84714051549072858073825340919230913071303120315060723152325082103210b197705331909150315021509530) = box30373_14_gram6_run0 :=
  box30373_14_gram6_run0_eq

private def box30373_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram6_run0 0 0 0 9 (116147007258322) false).map Grid.toRows)
private def box30373_14_gram6_left : Option (Grid 12) := box30373_14_gram6_leftRows.map Grid.ofRows
private theorem box30373_14_gram6_left_eq : splitChild? row30373Orientation.signs box30373_14_gram6_run0 0 0 0 9 (116147007258322) false = box30373_14_gram6_left := by decide +kernel

private def box30373_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram6_run0 0 0 0 9 (116147007258322) true).map Grid.toRows)
private def box30373_14_gram6_right : Option (Grid 12) := box30373_14_gram6_rightRows.map Grid.ofRows
private theorem box30373_14_gram6_right_eq : splitChild? row30373Orientation.signs box30373_14_gram6_run0 0 0 0 9 (116147007258322) true = box30373_14_gram6_right := by decide +kernel

private def box30373_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram6_left.bind (run row30373Orientation.signs 32 0x92b7b297b097b062b78092b7b297b097b172b062b780b09760b5b062b780b58060b5b06260b56582b580b297b09786b2b062849092b7b297978398539532405154909230))).map Grid.toRows)
private def box30373_14_gram7_run0 : Option (Grid 12) := box30373_14_gram7_run0Rows.map Grid.ofRows
private theorem box30373_14_gram7_run0_eq : (box30373_14_gram6_left.bind (run row30373Orientation.signs 32 0x92b7b297b097b062b78092b7b297b097b172b062b780b09760b5b062b780b58060b5b06260b56582b580b297b09786b2b062849092b7b297978398539532405154909230)) = box30373_14_gram7_run0 := by decide +kernel

private def box30373_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram7_run0.bind (run row30373Orientation.signs 2 0x92b7b297))).map Grid.toRows)
private def box30373_14_gram7_run32 : Option (Grid 12) := box30373_14_gram7_run32Rows.map Grid.ofRows
private theorem box30373_14_gram7_run32_eq : (box30373_14_gram7_run0.bind (run row30373Orientation.signs 2 0x92b7b297)) = box30373_14_gram7_run32 := by decide +kernel

private theorem box30373_14_gram7_run : box30373_14_gram6_left.bind (run row30373Orientation.signs 34 0x92b7b297b097b062b78092b7b297b097b172b062b780b09760b5b062b780b58060b5b06260b56582b580b297b09786b2b062849092b7b297978398539532405154909230) = box30373_14_gram7_run32 :=
  run_from_eq row30373Orientation.signs 32 2 0x92b7b297b097b062b78092b7b297b097b172b062b780b09760b5b062b780b58060b5b06260b56582b580b297b09786b2b062849092b7b297978398539532405154909230 box30373_14_gram7_run0_eq (box30373_14_gram7_run32_eq)

private def box30373_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram7_run32 0 0 0 5 (84849526388321) false).map Grid.toRows)
private def box30373_14_gram7_left : Option (Grid 12) := box30373_14_gram7_leftRows.map Grid.ofRows
private theorem box30373_14_gram7_left_eq : splitChild? row30373Orientation.signs box30373_14_gram7_run32 0 0 0 5 (84849526388321) false = box30373_14_gram7_left := by decide +kernel

private def box30373_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram7_run32 0 0 0 5 (84849526388321) true).map Grid.toRows)
private def box30373_14_gram7_right : Option (Grid 12) := box30373_14_gram7_rightRows.map Grid.ofRows
private theorem box30373_14_gram7_right_eq : splitChild? row30373Orientation.signs box30373_14_gram7_run32 0 0 0 5 (84849526388321) true = box30373_14_gram7_right := by decide +kernel

private def box30373_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram7_left.bind (run row30373Orientation.signs 9 0x321032757230213031207053325031502150))).map Grid.toRows)
private def box30373_14_gram8_run0 : Option (Grid 12) := box30373_14_gram8_run0Rows.map Grid.ofRows
private theorem box30373_14_gram8_run0_eq : (box30373_14_gram7_left.bind (run row30373Orientation.signs 9 0x321032757230213031207053325031502150)) = box30373_14_gram8_run0 := by decide +kernel

private theorem box30373_14_gram8_run : box30373_14_gram7_left.bind (run row30373Orientation.signs 9 0x321032757230213031207053325031502150) = box30373_14_gram8_run0 :=
  box30373_14_gram8_run0_eq

def box30373_14_gram8 : Tree 12 := .close 9 0x321032757230213031207053325031502150
private theorem box30373_14_gram8_checked : box30373_14_gram8.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram8_run (by decide +kernel)

private def box30373_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram7_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a671a6a19461a376926392a972a372a172ba6276a1ba71a271b780b1806350612092b7b097a2b696b5a19460b276a265926392ba72a972ba62b0629532b780b58092b7b297b097a2b696b596536582ba72ba62b062b780b58092b7b297b097a2b663b5b395b06286b1ba81b780b580b18071809650815092309130612092b7b297b0977285a184978380739853825371537053b062b78032508150315021509530))).map Grid.toRows)
private def box30373_14_gram9_run0 : Option (Grid 12) := box30373_14_gram9_run0Rows.map Grid.ofRows
private theorem box30373_14_gram9_run0_eq : (box30373_14_gram7_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a671a6a19461a376926392a972a372a172ba6276a1ba71a271b780b1806350612092b7b097a2b696b5a19460b276a265926392ba72a972ba62b0629532b780b58092b7b297b097a2b696b596536582ba72ba62b062b780b58092b7b297b097a2b663b5b395b06286b1ba81b780b580b18071809650815092309130612092b7b297b0977285a184978380739853825371537053b062b78032508150315021509530)) = box30373_14_gram9_run0 := by decide +kernel

private def box30373_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram9_run0.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a671a6a19461a376926392a972a372a172ba6276a1ba71a271b780b1806350612092b7b097a2b696b5a19460b276a265926392ba72a972ba62b0629532b780b58092b7b297b097a2b696b596536582ba72ba62b062b780b58092b7b297b097a2b6))).map Grid.toRows)
private def box30373_14_gram9_run32 : Option (Grid 12) := box30373_14_gram9_run32Rows.map Grid.ofRows
private theorem box30373_14_gram9_run32_eq : (box30373_14_gram9_run0.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a671a6a19461a376926392a972a372a172ba6276a1ba71a271b780b1806350612092b7b097a2b696b5a19460b276a265926392ba72a972ba62b0629532b780b58092b7b297b097a2b696b596536582ba72ba62b062b780b58092b7b297b097a2b6)) = box30373_14_gram9_run32 := by decide +kernel

private def box30373_14_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram9_run32.bind (run row30373Orientation.signs 19 0x21a7a2b6b2a671a6a19461a376926392a972a372a172ba6276a1ba71a271b780b18063506120))).map Grid.toRows)
private def box30373_14_gram9_run64 : Option (Grid 12) := box30373_14_gram9_run64Rows.map Grid.ofRows
private theorem box30373_14_gram9_run64_eq : (box30373_14_gram9_run32.bind (run row30373Orientation.signs 19 0x21a7a2b6b2a671a6a19461a376926392a972a372a172ba6276a1ba71a271b780b18063506120)) = box30373_14_gram9_run64 := by decide +kernel

private theorem box30373_14_gram9_run : box30373_14_gram7_right.bind (run row30373Orientation.signs 83 0x21a7a2b6b2a671a6a19461a376926392a972a372a172ba6276a1ba71a271b780b1806350612092b7b097a2b696b5a19460b276a265926392ba72a972ba62b0629532b780b58092b7b297b097a2b696b596536582ba72ba62b062b780b58092b7b297b097a2b663b5b395b06286b1ba81b780b580b18071809650815092309130612092b7b297b0977285a184978380739853825371537053b062b78032508150315021509530) = box30373_14_gram9_run64 :=
  run_from_eq row30373Orientation.signs 32 51 0x21a7a2b6b2a671a6a19461a376926392a972a372a172ba6276a1ba71a271b780b1806350612092b7b097a2b696b5a19460b276a265926392ba72a972ba62b0629532b780b58092b7b297b097a2b696b596536582ba72ba62b062b780b58092b7b297b097a2b663b5b395b06286b1ba81b780b580b18071809650815092309130612092b7b297b0977285a184978380739853825371537053b062b78032508150315021509530 box30373_14_gram9_run0_eq (run_from_eq row30373Orientation.signs 32 19 0x21a7a2b6b2a671a6a19461a376926392a972a372a172ba6276a1ba71a271b780b1806350612092b7b097a2b696b5a19460b276a265926392ba72a972ba62b0629532b780b58092b7b297b097a2b696b596536582ba72ba62b062b780b58092b7b297b097a2b6 box30373_14_gram9_run32_eq (box30373_14_gram9_run64_eq))

def box30373_14_gram9 : Tree 12 := .close 83 0x21a7a2b6b2a671a6a19461a376926392a972a372a172ba6276a1ba71a271b780b1806350612092b7b097a2b696b5a19460b276a265926392ba72a972ba62b0629532b780b58092b7b297b097a2b696b596536582ba72ba62b062b780b58092b7b297b097a2b663b5b395b06286b1ba81b780b580b18071809650815092309130612092b7b297b0977285a184978380739853825371537053b062b78032508150315021509530
private theorem box30373_14_gram9_checked : box30373_14_gram9.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box30373_14_gram9_run (by decide +kernel)

def box30373_14_gram7 : Tree 12 := .split 34 0x92b7b297b097b062b78092b7b297b097b172b062b780b09760b5b062b780b58060b5b06260b56582b580b297b09786b2b062849092b7b297978398539532405154909230 0 5 (84849526388321) box30373_14_gram8 box30373_14_gram9
private theorem box30373_14_gram7_checked : box30373_14_gram7.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box30373_14_gram7_run box30373_14_gram7_left_eq box30373_14_gram7_right_eq box30373_14_gram8_checked box30373_14_gram9_checked

private theorem box30373_14_gram10_run : box30373_14_gram6_right.bind (run row30373Orientation.signs 0 0x0) = box30373_14_gram6_right :=
  run_from_zero row30373Orientation.signs 0 box30373_14_gram6_right

private def box30373_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram6_right 0 0 0 5 (84849526388321) false).map Grid.toRows)
private def box30373_14_gram10_left : Option (Grid 12) := box30373_14_gram10_leftRows.map Grid.ofRows
private theorem box30373_14_gram10_left_eq : splitChild? row30373Orientation.signs box30373_14_gram6_right 0 0 0 5 (84849526388321) false = box30373_14_gram10_left := by decide +kernel

private def box30373_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram6_right 0 0 0 5 (84849526388321) true).map Grid.toRows)
private def box30373_14_gram10_right : Option (Grid 12) := box30373_14_gram10_rightRows.map Grid.ofRows
private theorem box30373_14_gram10_right_eq : splitChild? row30373Orientation.signs box30373_14_gram6_right 0 0 0 5 (84849526388321) true = box30373_14_gram10_right := by decide +kernel

private def box30373_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram10_left.bind (run row30373Orientation.signs 9 0x321032757230213031207053325031502150))).map Grid.toRows)
private def box30373_14_gram11_run0 : Option (Grid 12) := box30373_14_gram11_run0Rows.map Grid.ofRows
private theorem box30373_14_gram11_run0_eq : (box30373_14_gram10_left.bind (run row30373Orientation.signs 9 0x321032757230213031207053325031502150)) = box30373_14_gram11_run0 := by decide +kernel

private theorem box30373_14_gram11_run : box30373_14_gram10_left.bind (run row30373Orientation.signs 9 0x321032757230213031207053325031502150) = box30373_14_gram11_run0 :=
  box30373_14_gram11_run0_eq

def box30373_14_gram11 : Tree 12 := .close 9 0x321032757230213031207053325031502150
private theorem box30373_14_gram11_checked : box30373_14_gram11.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram11_run (by decide +kernel)

private def box30373_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram10_right.bind (run row30373Orientation.signs 32 0xa43232a1a2714231a321432171303120321042a721a7a2b6b2a6a194a972a372ba62ba81a871a271b180b297b097a2b6a194a972b172ba62ba71b780b180a97092b7b297b097a2b6a194a972ba81a081ba71b780b18092b7b097a2b6a194a972b172b062ba81b780b180a97092b7b297b097a2b6b062ba81b780b180b297b09760b5a184a084978398536582b172b0729532849074904390b780b5807180815092309130b297b09772859783807398539253825371537053405154903250315021509530))).map Grid.toRows)
private def box30373_14_gram12_run0 : Option (Grid 12) := box30373_14_gram12_run0Rows.map Grid.ofRows
private theorem box30373_14_gram12_run0_eq : (box30373_14_gram10_right.bind (run row30373Orientation.signs 32 0xa43232a1a2714231a321432171303120321042a721a7a2b6b2a6a194a972a372ba62ba81a871a271b180b297b097a2b6a194a972b172ba62ba71b780b180a97092b7b297b097a2b6a194a972ba81a081ba71b780b18092b7b097a2b6a194a972b172b062ba81b780b180a97092b7b297b097a2b6b062ba81b780b180b297b09760b5a184a084978398536582b172b0729532849074904390b780b5807180815092309130b297b09772859783807398539253825371537053405154903250315021509530)) = box30373_14_gram12_run0 := by decide +kernel

private def box30373_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram12_run0.bind (run row30373Orientation.signs 32 0xa43232a1a2714231a321432171303120321042a721a7a2b6b2a6a194a972a372ba62ba81a871a271b180b297b097a2b6a194a972b172ba62ba71b780b180a97092b7b297b097a2b6a194a972ba81a081ba71b780b18092b7b097a2b6a194a972b172b062ba81b780b180a97092b7b297b097a2b6b062ba81b780b180b297b09760b5a184))).map Grid.toRows)
private def box30373_14_gram12_run32 : Option (Grid 12) := box30373_14_gram12_run32Rows.map Grid.ofRows
private theorem box30373_14_gram12_run32_eq : (box30373_14_gram12_run0.bind (run row30373Orientation.signs 32 0xa43232a1a2714231a321432171303120321042a721a7a2b6b2a6a194a972a372ba62ba81a871a271b180b297b097a2b6a194a972b172ba62ba71b780b180a97092b7b297b097a2b6a194a972ba81a081ba71b780b18092b7b097a2b6a194a972b172b062ba81b780b180a97092b7b297b097a2b6b062ba81b780b180b297b09760b5a184)) = box30373_14_gram12_run32 := by decide +kernel

private def box30373_14_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram12_run32.bind (run row30373Orientation.signs 32 0xa43232a1a2714231a321432171303120321042a721a7a2b6b2a6a194a972a372ba62ba81a871a271b180b297b097a2b6a194a972b172ba62ba71b780b180a97092b7b297))).map Grid.toRows)
private def box30373_14_gram12_run64 : Option (Grid 12) := box30373_14_gram12_run64Rows.map Grid.ofRows
private theorem box30373_14_gram12_run64_eq : (box30373_14_gram12_run32.bind (run row30373Orientation.signs 32 0xa43232a1a2714231a321432171303120321042a721a7a2b6b2a6a194a972a372ba62ba81a871a271b180b297b097a2b6a194a972b172ba62ba71b780b180a97092b7b297)) = box30373_14_gram12_run64 := by decide +kernel

private def box30373_14_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram12_run64.bind (run row30373Orientation.signs 2 0xa43232a1))).map Grid.toRows)
private def box30373_14_gram12_run96 : Option (Grid 12) := box30373_14_gram12_run96Rows.map Grid.ofRows
private theorem box30373_14_gram12_run96_eq : (box30373_14_gram12_run64.bind (run row30373Orientation.signs 2 0xa43232a1)) = box30373_14_gram12_run96 := by decide +kernel

private theorem box30373_14_gram12_run : box30373_14_gram10_right.bind (run row30373Orientation.signs 98 0xa43232a1a2714231a321432171303120321042a721a7a2b6b2a6a194a972a372ba62ba81a871a271b180b297b097a2b6a194a972b172ba62ba71b780b180a97092b7b297b097a2b6a194a972ba81a081ba71b780b18092b7b097a2b6a194a972b172b062ba81b780b180a97092b7b297b097a2b6b062ba81b780b180b297b09760b5a184a084978398536582b172b0729532849074904390b780b5807180815092309130b297b09772859783807398539253825371537053405154903250315021509530) = box30373_14_gram12_run96 :=
  run_from_eq row30373Orientation.signs 32 66 0xa43232a1a2714231a321432171303120321042a721a7a2b6b2a6a194a972a372ba62ba81a871a271b180b297b097a2b6a194a972b172ba62ba71b780b180a97092b7b297b097a2b6a194a972ba81a081ba71b780b18092b7b097a2b6a194a972b172b062ba81b780b180a97092b7b297b097a2b6b062ba81b780b180b297b09760b5a184a084978398536582b172b0729532849074904390b780b5807180815092309130b297b09772859783807398539253825371537053405154903250315021509530 box30373_14_gram12_run0_eq (run_from_eq row30373Orientation.signs 32 34 0xa43232a1a2714231a321432171303120321042a721a7a2b6b2a6a194a972a372ba62ba81a871a271b180b297b097a2b6a194a972b172ba62ba71b780b180a97092b7b297b097a2b6a194a972ba81a081ba71b780b18092b7b097a2b6a194a972b172b062ba81b780b180a97092b7b297b097a2b6b062ba81b780b180b297b09760b5a184 box30373_14_gram12_run32_eq (run_from_eq row30373Orientation.signs 32 2 0xa43232a1a2714231a321432171303120321042a721a7a2b6b2a6a194a972a372ba62ba81a871a271b180b297b097a2b6a194a972b172ba62ba71b780b180a97092b7b297 box30373_14_gram12_run64_eq (box30373_14_gram12_run96_eq)))

def box30373_14_gram12 : Tree 12 := .close 98 0xa43232a1a2714231a321432171303120321042a721a7a2b6b2a6a194a972a372ba62ba81a871a271b180b297b097a2b6a194a972b172ba62ba71b780b180a97092b7b297b097a2b6a194a972ba81a081ba71b780b18092b7b097a2b6a194a972b172b062ba81b780b180a97092b7b297b097a2b6b062ba81b780b180b297b09760b5a184a084978398536582b172b0729532849074904390b780b5807180815092309130b297b09772859783807398539253825371537053405154903250315021509530
private theorem box30373_14_gram12_checked : box30373_14_gram12.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box30373_14_gram12_run (by decide +kernel)

def box30373_14_gram10 : Tree 12 := .split 0 0x0 0 5 (84849526388321) box30373_14_gram11 box30373_14_gram12
private theorem box30373_14_gram10_checked : box30373_14_gram10.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram10_run box30373_14_gram10_left_eq box30373_14_gram10_right_eq box30373_14_gram11_checked box30373_14_gram12_checked

def box30373_14_gram6 : Tree 12 := .split 24 0x84714051549072858073825340919230913071303120315060723152325082103210b197705331909150315021509530 0 9 (116147007258322) box30373_14_gram7 box30373_14_gram10
private theorem box30373_14_gram6_checked : box30373_14_gram6.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box30373_14_gram6_run box30373_14_gram6_left_eq box30373_14_gram6_right_eq box30373_14_gram7_checked box30373_14_gram10_checked

private def box30373_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram5_right.bind (run row30373Orientation.signs 19 0x8410b07272854091825091308210b297b197b097978380739853705392509150315021509530))).map Grid.toRows)
private def box30373_14_gram13_run0 : Option (Grid 12) := box30373_14_gram13_run0Rows.map Grid.ofRows
private theorem box30373_14_gram13_run0_eq : (box30373_14_gram5_right.bind (run row30373Orientation.signs 19 0x8410b07272854091825091308210b297b197b097978380739853705392509150315021509530)) = box30373_14_gram13_run0 := by decide +kernel

private theorem box30373_14_gram13_run : box30373_14_gram5_right.bind (run row30373Orientation.signs 19 0x8410b07272854091825091308210b297b197b097978380739853705392509150315021509530) = box30373_14_gram13_run0 :=
  box30373_14_gram13_run0_eq

private def box30373_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram13_run0 0 0 0 9 (116147007258322) false).map Grid.toRows)
private def box30373_14_gram13_left : Option (Grid 12) := box30373_14_gram13_leftRows.map Grid.ofRows
private theorem box30373_14_gram13_left_eq : splitChild? row30373Orientation.signs box30373_14_gram13_run0 0 0 0 9 (116147007258322) false = box30373_14_gram13_left := by decide +kernel

private def box30373_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram13_run0 0 0 0 9 (116147007258322) true).map Grid.toRows)
private def box30373_14_gram13_right : Option (Grid 12) := box30373_14_gram13_rightRows.map Grid.ofRows
private theorem box30373_14_gram13_right_eq : splitChild? row30373Orientation.signs box30373_14_gram13_run0 0 0 0 9 (116147007258322) true = box30373_14_gram13_right := by decide +kernel

private def box30373_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram13_left.bind (run row30373Orientation.signs 32 0x71a6a1867685a194715376a26592a972915286b1b180718092508150315021509530913096209520b120612092b7b297b097a2b696b5709350939783985360b2b072ba62ba81b780b580b18092508150b5209520b12092b7b297b097a2b660b5a184965365b263b2b072ba818490b780b580b180b39892b7b397b297b09763b57285a184978380739853825365b2b052405184905490b5809250325081503150215095303210b398b297b0978093709350939783985340515490319092509530))).map Grid.toRows)
private def box30373_14_gram14_run0 : Option (Grid 12) := box30373_14_gram14_run0Rows.map Grid.ofRows
private theorem box30373_14_gram14_run0_eq : (box30373_14_gram13_left.bind (run row30373Orientation.signs 32 0x71a6a1867685a194715376a26592a972915286b1b180718092508150315021509530913096209520b120612092b7b297b097a2b696b5709350939783985360b2b072ba62ba81b780b580b18092508150b5209520b12092b7b297b097a2b660b5a184965365b263b2b072ba818490b780b580b180b39892b7b397b297b09763b57285a184978380739853825365b2b052405184905490b5809250325081503150215095303210b398b297b0978093709350939783985340515490319092509530)) = box30373_14_gram14_run0 := by decide +kernel

private def box30373_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram14_run0.bind (run row30373Orientation.signs 32 0x71a6a1867685a194715376a26592a972915286b1b180718092508150315021509530913096209520b120612092b7b297b097a2b696b5709350939783985360b2b072ba62ba81b780b580b18092508150b5209520b12092b7b297b097a2b660b5a184965365b263b2b072ba818490b780b580b180b39892b7b397b297b09763b5))).map Grid.toRows)
private def box30373_14_gram14_run32 : Option (Grid 12) := box30373_14_gram14_run32Rows.map Grid.ofRows
private theorem box30373_14_gram14_run32_eq : (box30373_14_gram14_run0.bind (run row30373Orientation.signs 32 0x71a6a1867685a194715376a26592a972915286b1b180718092508150315021509530913096209520b120612092b7b297b097a2b696b5709350939783985360b2b072ba62ba81b780b580b18092508150b5209520b12092b7b297b097a2b660b5a184965365b263b2b072ba818490b780b580b180b39892b7b397b297b09763b5)) = box30373_14_gram14_run32 := by decide +kernel

private def box30373_14_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram14_run32.bind (run row30373Orientation.signs 32 0x71a6a1867685a194715376a26592a972915286b1b180718092508150315021509530913096209520b120612092b7b297b097a2b696b5709350939783985360b2))).map Grid.toRows)
private def box30373_14_gram14_run64 : Option (Grid 12) := box30373_14_gram14_run64Rows.map Grid.ofRows
private theorem box30373_14_gram14_run64_eq : (box30373_14_gram14_run32.bind (run row30373Orientation.signs 32 0x71a6a1867685a194715376a26592a972915286b1b180718092508150315021509530913096209520b120612092b7b297b097a2b696b5709350939783985360b2)) = box30373_14_gram14_run64 := by decide +kernel

private theorem box30373_14_gram14_run : box30373_14_gram13_left.bind (run row30373Orientation.signs 96 0x71a6a1867685a194715376a26592a972915286b1b180718092508150315021509530913096209520b120612092b7b297b097a2b696b5709350939783985360b2b072ba62ba81b780b580b18092508150b5209520b12092b7b297b097a2b660b5a184965365b263b2b072ba818490b780b580b180b39892b7b397b297b09763b57285a184978380739853825365b2b052405184905490b5809250325081503150215095303210b398b297b0978093709350939783985340515490319092509530) = box30373_14_gram14_run64 :=
  run_from_eq row30373Orientation.signs 32 64 0x71a6a1867685a194715376a26592a972915286b1b180718092508150315021509530913096209520b120612092b7b297b097a2b696b5709350939783985360b2b072ba62ba81b780b580b18092508150b5209520b12092b7b297b097a2b660b5a184965365b263b2b072ba818490b780b580b180b39892b7b397b297b09763b57285a184978380739853825365b2b052405184905490b5809250325081503150215095303210b398b297b0978093709350939783985340515490319092509530 box30373_14_gram14_run0_eq (run_from_eq row30373Orientation.signs 32 32 0x71a6a1867685a194715376a26592a972915286b1b180718092508150315021509530913096209520b120612092b7b297b097a2b696b5709350939783985360b2b072ba62ba81b780b580b18092508150b5209520b12092b7b297b097a2b660b5a184965365b263b2b072ba818490b780b580b180b39892b7b397b297b09763b5 box30373_14_gram14_run32_eq (box30373_14_gram14_run64_eq))

def box30373_14_gram14 : Tree 12 := .close 96 0x71a6a1867685a194715376a26592a972915286b1b180718092508150315021509530913096209520b120612092b7b297b097a2b696b5709350939783985360b2b072ba62ba81b780b580b18092508150b5209520b12092b7b297b097a2b660b5a184965365b263b2b072ba818490b780b580b180b39892b7b397b297b09763b57285a184978380739853825365b2b052405184905490b5809250325081503150215095303210b398b297b0978093709350939783985340515490319092509530
private theorem box30373_14_gram14_checked : box30373_14_gram14.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram14_run (by decide +kernel)

private def box30373_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram13_right.bind (run row30373Orientation.signs 23 0x92b7b097b072b780b297b097b072b780b072927092b7b29772858253439032503210b09780934051549031909150))).map Grid.toRows)
private def box30373_14_gram15_run0 : Option (Grid 12) := box30373_14_gram15_run0Rows.map Grid.ofRows
private theorem box30373_14_gram15_run0_eq : (box30373_14_gram13_right.bind (run row30373Orientation.signs 23 0x92b7b097b072b780b297b097b072b780b072927092b7b29772858253439032503210b09780934051549031909150)) = box30373_14_gram15_run0 := by decide +kernel

private theorem box30373_14_gram15_run : box30373_14_gram13_right.bind (run row30373Orientation.signs 23 0x92b7b097b072b780b297b097b072b780b072927092b7b29772858253439032503210b09780934051549031909150) = box30373_14_gram15_run0 :=
  box30373_14_gram15_run0_eq

private def box30373_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram15_run0 0 0 0 5 (107189042063385) false).map Grid.toRows)
private def box30373_14_gram15_left : Option (Grid 12) := box30373_14_gram15_leftRows.map Grid.ofRows
private theorem box30373_14_gram15_left_eq : splitChild? row30373Orientation.signs box30373_14_gram15_run0 0 0 0 5 (107189042063385) false = box30373_14_gram15_left := by decide +kernel

private def box30373_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram15_run0 0 0 0 5 (107189042063385) true).map Grid.toRows)
private def box30373_14_gram15_right : Option (Grid 12) := box30373_14_gram15_rightRows.map Grid.ofRows
private theorem box30373_14_gram15_right_eq : splitChild? row30373Orientation.signs box30373_14_gram15_run0 0 0 0 5 (107189042063385) true = box30373_14_gram15_right := by decide +kernel

private def box30373_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram15_left.bind (run row30373Orientation.signs 32 0xb2a6ba72a271b780b097a2b6a194a972ba62ba71b297a2b6a194ba72a972b172ba62b78092b7b297b097a2b6b072ba81b780b180b0977285a1848253b172b0728490b7807180927081509130321092b7b297b0977285978398538253715380537053405154903250315021509530))).map Grid.toRows)
private def box30373_14_gram16_run0 : Option (Grid 12) := box30373_14_gram16_run0Rows.map Grid.ofRows
private theorem box30373_14_gram16_run0_eq : (box30373_14_gram15_left.bind (run row30373Orientation.signs 32 0xb2a6ba72a271b780b097a2b6a194a972ba62ba71b297a2b6a194ba72a972b172ba62b78092b7b297b097a2b6b072ba81b780b180b0977285a1848253b172b0728490b7807180927081509130321092b7b297b0977285978398538253715380537053405154903250315021509530)) = box30373_14_gram16_run0 := by decide +kernel

private def box30373_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram16_run0.bind (run row30373Orientation.signs 23 0xb2a6ba72a271b780b097a2b6a194a972ba62ba71b297a2b6a194ba72a972b172ba62b78092b7b297b097a2b6b072))).map Grid.toRows)
private def box30373_14_gram16_run32 : Option (Grid 12) := box30373_14_gram16_run32Rows.map Grid.ofRows
private theorem box30373_14_gram16_run32_eq : (box30373_14_gram16_run0.bind (run row30373Orientation.signs 23 0xb2a6ba72a271b780b097a2b6a194a972ba62ba71b297a2b6a194ba72a972b172ba62b78092b7b297b097a2b6b072)) = box30373_14_gram16_run32 := by decide +kernel

private theorem box30373_14_gram16_run : box30373_14_gram15_left.bind (run row30373Orientation.signs 55 0xb2a6ba72a271b780b097a2b6a194a972ba62ba71b297a2b6a194ba72a972b172ba62b78092b7b297b097a2b6b072ba81b780b180b0977285a1848253b172b0728490b7807180927081509130321092b7b297b0977285978398538253715380537053405154903250315021509530) = box30373_14_gram16_run32 :=
  run_from_eq row30373Orientation.signs 32 23 0xb2a6ba72a271b780b097a2b6a194a972ba62ba71b297a2b6a194ba72a972b172ba62b78092b7b297b097a2b6b072ba81b780b180b0977285a1848253b172b0728490b7807180927081509130321092b7b297b0977285978398538253715380537053405154903250315021509530 box30373_14_gram16_run0_eq (box30373_14_gram16_run32_eq)

def box30373_14_gram16 : Tree 12 := .close 55 0xb2a6ba72a271b780b097a2b6a194a972ba62ba71b297a2b6a194ba72a972b172ba62b78092b7b297b097a2b6b072ba81b780b180b0977285a1848253b172b0728490b7807180927081509130321092b7b297b0977285978398538253715380537053405154903250315021509530
private theorem box30373_14_gram16_checked : box30373_14_gram16.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram16_run (by decide +kernel)

private def box30373_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram15_right.bind (run row30373Orientation.signs 32 0x907497a274a27492a972a94240814231402181503150215084b992b742a7a2b650937492b472ba62ba81405142315490b780b1809520b12074b992b7b297b097a2b67285a174825374924392b072ba814231b780b180718092708150b120321092b7b297b0977285a17480939783985382537153705374924392b472b172b05274324231b780b5807180925032508150315021509530))).map Grid.toRows)
private def box30373_14_gram17_run0 : Option (Grid 12) := box30373_14_gram17_run0Rows.map Grid.ofRows
private theorem box30373_14_gram17_run0_eq : (box30373_14_gram15_right.bind (run row30373Orientation.signs 32 0x907497a274a27492a972a94240814231402181503150215084b992b742a7a2b650937492b472ba62ba81405142315490b780b1809520b12074b992b7b297b097a2b67285a174825374924392b072ba814231b780b180718092708150b120321092b7b297b0977285a17480939783985382537153705374924392b472b172b05274324231b780b5807180925032508150315021509530)) = box30373_14_gram17_run0 := by decide +kernel

private def box30373_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram17_run0.bind (run row30373Orientation.signs 32 0x907497a274a27492a972a94240814231402181503150215084b992b742a7a2b650937492b472ba62ba81405142315490b780b1809520b12074b992b7b297b097a2b67285a174825374924392b072ba814231b780b180))).map Grid.toRows)
private def box30373_14_gram17_run32 : Option (Grid 12) := box30373_14_gram17_run32Rows.map Grid.ofRows
private theorem box30373_14_gram17_run32_eq : (box30373_14_gram17_run0.bind (run row30373Orientation.signs 32 0x907497a274a27492a972a94240814231402181503150215084b992b742a7a2b650937492b472ba62ba81405142315490b780b1809520b12074b992b7b297b097a2b67285a174825374924392b072ba814231b780b180)) = box30373_14_gram17_run32 := by decide +kernel

private def box30373_14_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram17_run32.bind (run row30373Orientation.signs 11 0x907497a274a27492a972a94240814231402181503150))).map Grid.toRows)
private def box30373_14_gram17_run64 : Option (Grid 12) := box30373_14_gram17_run64Rows.map Grid.ofRows
private theorem box30373_14_gram17_run64_eq : (box30373_14_gram17_run32.bind (run row30373Orientation.signs 11 0x907497a274a27492a972a94240814231402181503150)) = box30373_14_gram17_run64 := by decide +kernel

private theorem box30373_14_gram17_run : box30373_14_gram15_right.bind (run row30373Orientation.signs 75 0x907497a274a27492a972a94240814231402181503150215084b992b742a7a2b650937492b472ba62ba81405142315490b780b1809520b12074b992b7b297b097a2b67285a174825374924392b072ba814231b780b180718092708150b120321092b7b297b0977285a17480939783985382537153705374924392b472b172b05274324231b780b5807180925032508150315021509530) = box30373_14_gram17_run64 :=
  run_from_eq row30373Orientation.signs 32 43 0x907497a274a27492a972a94240814231402181503150215084b992b742a7a2b650937492b472ba62ba81405142315490b780b1809520b12074b992b7b297b097a2b67285a174825374924392b072ba814231b780b180718092708150b120321092b7b297b0977285a17480939783985382537153705374924392b472b172b05274324231b780b5807180925032508150315021509530 box30373_14_gram17_run0_eq (run_from_eq row30373Orientation.signs 32 11 0x907497a274a27492a972a94240814231402181503150215084b992b742a7a2b650937492b472ba62ba81405142315490b780b1809520b12074b992b7b297b097a2b67285a174825374924392b072ba814231b780b180 box30373_14_gram17_run32_eq (box30373_14_gram17_run64_eq))

def box30373_14_gram17 : Tree 12 := .close 75 0x907497a274a27492a972a94240814231402181503150215084b992b742a7a2b650937492b472ba62ba81405142315490b780b1809520b12074b992b7b297b097a2b67285a174825374924392b072ba814231b780b180718092708150b120321092b7b297b0977285a17480939783985382537153705374924392b472b172b05274324231b780b5807180925032508150315021509530
private theorem box30373_14_gram17_checked : box30373_14_gram17.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box30373_14_gram17_run (by decide +kernel)

def box30373_14_gram15 : Tree 12 := .split 23 0x92b7b097b072b780b297b097b072b780b072927092b7b29772858253439032503210b09780934051549031909150 0 5 (107189042063385) box30373_14_gram16 box30373_14_gram17
private theorem box30373_14_gram15_checked : box30373_14_gram15.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram15_run box30373_14_gram15_left_eq box30373_14_gram15_right_eq box30373_14_gram16_checked box30373_14_gram17_checked

def box30373_14_gram13 : Tree 12 := .split 19 0x8410b07272854091825091308210b297b197b097978380739853705392509150315021509530 0 9 (116147007258322) box30373_14_gram14 box30373_14_gram15
private theorem box30373_14_gram13_checked : box30373_14_gram13.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram13_run box30373_14_gram13_left_eq box30373_14_gram13_right_eq box30373_14_gram14_checked box30373_14_gram15_checked

def box30373_14_gram5 : Tree 12 := .split 1 0x9180 0 5 (96019284225853) box30373_14_gram6 box30373_14_gram13
private theorem box30373_14_gram5_checked : box30373_14_gram5.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram5_run box30373_14_gram5_left_eq box30373_14_gram5_right_eq box30373_14_gram6_checked box30373_14_gram13_checked

def box30373_14_gram3 : Tree 12 := .split 10 0x92b7b29721509230509395839870327090537053 0 9 (102825238181339) box30373_14_gram4 box30373_14_gram5
private theorem box30373_14_gram3_checked : box30373_14_gram3.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram3_run box30373_14_gram3_left_eq box30373_14_gram3_right_eq box30373_14_gram4_checked box30373_14_gram5_checked

def box30373_14_gram1 : Tree 12 := .split 1 0x7093 0 5 (73679768550789) box30373_14_gram2 box30373_14_gram3
theorem box30373_14_gram1_checked : box30373_14_gram1.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box30373_14_gram1_run box30373_14_gram1_left_eq box30373_14_gram1_right_eq box30373_14_gram2_checked box30373_14_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
