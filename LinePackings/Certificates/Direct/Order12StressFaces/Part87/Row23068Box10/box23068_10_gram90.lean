module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box10.Bounds

/-! # Gram checks for row 23068 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_10_gram60_right.bind (run row23068Orientation.signs 29 0x61b565b285b1b185b25385b1b781b38153813210b185215385b15381b1857185a184875385b1b251b18585b1438181b5b185ba81213071203210))).map Grid.toRows)
private def box23068_10_gram90_run0 : Option (Grid 12) := box23068_10_gram90_run0Rows.map Grid.ofRows
private theorem box23068_10_gram90_run0_eq : (box23068_10_gram60_right.bind (run row23068Orientation.signs 29 0x61b565b285b1b185b25385b1b781b38153813210b185215385b15381b1857185a184875385b1b251b18585b1438181b5b185ba81213071203210)) = box23068_10_gram90_run0 := by decide +kernel

private theorem box23068_10_gram90_run : box23068_10_gram60_right.bind (run row23068Orientation.signs 29 0x61b565b285b1b185b25385b1b781b38153813210b185215385b15381b1857185a184875385b1b251b18585b1438181b5b185ba81213071203210) = box23068_10_gram90_run0 :=
  box23068_10_gram90_run0_eq

private def box23068_10_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram90_run0 0 0 0 5 (186364358712029) false).map Grid.toRows)
private def box23068_10_gram90_left : Option (Grid 12) := box23068_10_gram90_leftRows.map Grid.ofRows
private theorem box23068_10_gram90_left_eq : splitChild? row23068Orientation.signs box23068_10_gram90_run0 0 0 0 5 (186364358712029) false = box23068_10_gram90_left := by decide +kernel

private def box23068_10_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram90_run0 0 0 0 5 (186364358712029) true).map Grid.toRows)
private def box23068_10_gram90_right : Option (Grid 12) := box23068_10_gram90_rightRows.map Grid.ofRows
private theorem box23068_10_gram90_right_eq : splitChild? row23068Orientation.signs box23068_10_gram90_run0 0 0 0 5 (186364358712029) true = box23068_10_gram90_right := by decide +kernel

private def box23068_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_10_gram90_left.bind (run row23068Orientation.signs 3 0xb18585315310))).map Grid.toRows)
private def box23068_10_gram91_run0 : Option (Grid 12) := box23068_10_gram91_run0Rows.map Grid.ofRows
private theorem box23068_10_gram91_run0_eq : (box23068_10_gram90_left.bind (run row23068Orientation.signs 3 0xb18585315310)) = box23068_10_gram91_run0 := by decide +kernel

private theorem box23068_10_gram91_run : box23068_10_gram90_left.bind (run row23068Orientation.signs 3 0xb18585315310) = box23068_10_gram91_run0 :=
  box23068_10_gram91_run0_eq

def box23068_10_gram91 : Tree 12 := .close 3 0xb18585315310
private theorem box23068_10_gram91_checked : box23068_10_gram91.checkToFrom row23068Orientation.signs (fun _ => false) box23068_10_gram90_left = true :=
  Tree.checkToFrom_close_eq box23068_10_gram91_run (by decide +kernel)

private theorem box23068_10_gram92_run : box23068_10_gram90_right.bind (run row23068Orientation.signs 0 0x0) = box23068_10_gram90_right :=
  run_from_zero row23068Orientation.signs 0 box23068_10_gram90_right

private def box23068_10_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram90_right 0 0 0 5 (197108018413401) false).map Grid.toRows)
private def box23068_10_gram92_left : Option (Grid 12) := box23068_10_gram92_leftRows.map Grid.ofRows
private theorem box23068_10_gram92_left_eq : splitChild? row23068Orientation.signs box23068_10_gram90_right 0 0 0 5 (197108018413401) false = box23068_10_gram92_left := by decide +kernel

private def box23068_10_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_10_gram90_right 0 0 0 5 (197108018413401) true).map Grid.toRows)
private def box23068_10_gram92_right : Option (Grid 12) := box23068_10_gram92_rightRows.map Grid.ofRows
private theorem box23068_10_gram92_right_eq : splitChild? row23068Orientation.signs box23068_10_gram90_right 0 0 0 5 (197108018413401) true = box23068_10_gram92_right := by decide +kernel

private def box23068_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_10_gram92_left.bind (run row23068Orientation.signs 3 0x81b585315310))).map Grid.toRows)
private def box23068_10_gram93_run0 : Option (Grid 12) := box23068_10_gram93_run0Rows.map Grid.ofRows
private theorem box23068_10_gram93_run0_eq : (box23068_10_gram92_left.bind (run row23068Orientation.signs 3 0x81b585315310)) = box23068_10_gram93_run0 := by decide +kernel

private theorem box23068_10_gram93_run : box23068_10_gram92_left.bind (run row23068Orientation.signs 3 0x81b585315310) = box23068_10_gram93_run0 :=
  box23068_10_gram93_run0_eq

def box23068_10_gram93 : Tree 12 := .close 3 0x81b585315310
private theorem box23068_10_gram93_checked : box23068_10_gram93.checkToFrom row23068Orientation.signs (fun _ => false) box23068_10_gram92_left = true :=
  Tree.checkToFrom_close_eq box23068_10_gram93_run (by decide +kernel)

private def box23068_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_10_gram92_right.bind (run row23068Orientation.signs 32 0x732171a8a17487537453753254327132437173214321429771949273713274b1b7517321b7a8719487537532713274b1b751732192b03210b7a87194875321537532713274b1b261b75173213210b7a87194875321537532713274b1b781ba71b7517321719474b1b781b751b7a87194753274b1ba71b75142313210b7a842977194a18421537532713274b1ba71b751845143513210b7a87194875321537532713274b154b1b751b4603210b7a871948753745321537532713254b1406191b061b0b960b4603210b2532153b732b261b351b051325021505310))).map Grid.toRows)
private def box23068_10_gram94_run0 : Option (Grid 12) := box23068_10_gram94_run0Rows.map Grid.ofRows
private theorem box23068_10_gram94_run0_eq : (box23068_10_gram92_right.bind (run row23068Orientation.signs 32 0x732171a8a17487537453753254327132437173214321429771949273713274b1b7517321b7a8719487537532713274b1b751732192b03210b7a87194875321537532713274b1b261b75173213210b7a87194875321537532713274b1b781ba71b7517321719474b1b781b751b7a87194753274b1ba71b75142313210b7a842977194a18421537532713274b1ba71b751845143513210b7a87194875321537532713274b154b1b751b4603210b7a871948753745321537532713254b1406191b061b0b960b4603210b2532153b732b261b351b051325021505310)) = box23068_10_gram94_run0 := by decide +kernel

private def box23068_10_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_10_gram94_run0.bind (run row23068Orientation.signs 32 0x732171a8a17487537453753254327132437173214321429771949273713274b1b7517321b7a8719487537532713274b1b751732192b03210b7a87194875321537532713274b1b261b75173213210b7a87194875321537532713274b1b781ba71b7517321719474b1b781b751b7a87194753274b1ba71b75142313210b7a842977194a18421537532713274b1ba71b751845143513210b7a87194))).map Grid.toRows)
private def box23068_10_gram94_run32 : Option (Grid 12) := box23068_10_gram94_run32Rows.map Grid.ofRows
private theorem box23068_10_gram94_run32_eq : (box23068_10_gram94_run0.bind (run row23068Orientation.signs 32 0x732171a8a17487537453753254327132437173214321429771949273713274b1b7517321b7a8719487537532713274b1b751732192b03210b7a87194875321537532713274b1b261b75173213210b7a87194875321537532713274b1b781ba71b7517321719474b1b781b751b7a87194753274b1ba71b75142313210b7a842977194a18421537532713274b1ba71b751845143513210b7a87194)) = box23068_10_gram94_run32 := by decide +kernel

private def box23068_10_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_10_gram94_run32.bind (run row23068Orientation.signs 32 0x732171a8a17487537453753254327132437173214321429771949273713274b1b7517321b7a8719487537532713274b1b751732192b03210b7a87194875321537532713274b1b261b75173213210b7a871948753215375327132))).map Grid.toRows)
private def box23068_10_gram94_run64 : Option (Grid 12) := box23068_10_gram94_run64Rows.map Grid.ofRows
private theorem box23068_10_gram94_run64_eq : (box23068_10_gram94_run32.bind (run row23068Orientation.signs 32 0x732171a8a17487537453753254327132437173214321429771949273713274b1b7517321b7a8719487537532713274b1b751732192b03210b7a87194875321537532713274b1b261b75173213210b7a871948753215375327132)) = box23068_10_gram94_run64 := by decide +kernel

private def box23068_10_gram94_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_10_gram94_run64.bind (run row23068Orientation.signs 13 0x732171a8a1748753745375325432713243717321432142977194))).map Grid.toRows)
private def box23068_10_gram94_run96 : Option (Grid 12) := box23068_10_gram94_run96Rows.map Grid.ofRows
private theorem box23068_10_gram94_run96_eq : (box23068_10_gram94_run64.bind (run row23068Orientation.signs 13 0x732171a8a1748753745375325432713243717321432142977194)) = box23068_10_gram94_run96 := by decide +kernel

private theorem box23068_10_gram94_run : box23068_10_gram92_right.bind (run row23068Orientation.signs 109 0x732171a8a17487537453753254327132437173214321429771949273713274b1b7517321b7a8719487537532713274b1b751732192b03210b7a87194875321537532713274b1b261b75173213210b7a87194875321537532713274b1b781ba71b7517321719474b1b781b751b7a87194753274b1ba71b75142313210b7a842977194a18421537532713274b1ba71b751845143513210b7a87194875321537532713274b154b1b751b4603210b7a871948753745321537532713254b1406191b061b0b960b4603210b2532153b732b261b351b051325021505310) = box23068_10_gram94_run96 :=
  run_from_eq row23068Orientation.signs 32 77 0x732171a8a17487537453753254327132437173214321429771949273713274b1b7517321b7a8719487537532713274b1b751732192b03210b7a87194875321537532713274b1b261b75173213210b7a87194875321537532713274b1b781ba71b7517321719474b1b781b751b7a87194753274b1ba71b75142313210b7a842977194a18421537532713274b1ba71b751845143513210b7a87194875321537532713274b154b1b751b4603210b7a871948753745321537532713254b1406191b061b0b960b4603210b2532153b732b261b351b051325021505310 box23068_10_gram94_run0_eq (run_from_eq row23068Orientation.signs 32 45 0x732171a8a17487537453753254327132437173214321429771949273713274b1b7517321b7a8719487537532713274b1b751732192b03210b7a87194875321537532713274b1b261b75173213210b7a87194875321537532713274b1b781ba71b7517321719474b1b781b751b7a87194753274b1ba71b75142313210b7a842977194a18421537532713274b1ba71b751845143513210b7a87194 box23068_10_gram94_run32_eq (run_from_eq row23068Orientation.signs 32 13 0x732171a8a17487537453753254327132437173214321429771949273713274b1b7517321b7a8719487537532713274b1b751732192b03210b7a87194875321537532713274b1b261b75173213210b7a871948753215375327132 box23068_10_gram94_run64_eq (box23068_10_gram94_run96_eq)))

def box23068_10_gram94 : Tree 12 := .close 109 0x732171a8a17487537453753254327132437173214321429771949273713274b1b7517321b7a8719487537532713274b1b751732192b03210b7a87194875321537532713274b1b261b75173213210b7a87194875321537532713274b1b781ba71b7517321719474b1b781b751b7a87194753274b1ba71b75142313210b7a842977194a18421537532713274b1ba71b751845143513210b7a87194875321537532713274b154b1b751b4603210b7a871948753745321537532713254b1406191b061b0b960b4603210b2532153b732b261b351b051325021505310
private theorem box23068_10_gram94_checked : box23068_10_gram94.checkToFrom row23068Orientation.signs (fun _ => false) box23068_10_gram92_right = true :=
  Tree.checkToFrom_close_eq box23068_10_gram94_run (by decide +kernel)

def box23068_10_gram92 : Tree 12 := .split 0 0x0 0 5 (197108018413401) box23068_10_gram93 box23068_10_gram94
private theorem box23068_10_gram92_checked : box23068_10_gram92.checkToFrom row23068Orientation.signs (fun _ => false) box23068_10_gram90_right = true :=
  Tree.checkToFrom_split_eq box23068_10_gram92_run box23068_10_gram92_left_eq box23068_10_gram92_right_eq box23068_10_gram93_checked box23068_10_gram94_checked

def box23068_10_gram90 : Tree 12 := .split 29 0x61b565b285b1b185b25385b1b781b38153813210b185215385b15381b1857185a184875385b1b251b18585b1438181b5b185ba81213071203210 0 5 (186364358712029) box23068_10_gram91 box23068_10_gram92
theorem box23068_10_gram90_checked : box23068_10_gram90.checkToFrom row23068Orientation.signs (fun _ => false) box23068_10_gram60_right = true :=
  Tree.checkToFrom_split_eq box23068_10_gram90_run box23068_10_gram90_left_eq box23068_10_gram90_right_eq box23068_10_gram91_checked box23068_10_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
