module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box06.Bounds

/-! # Gram checks for row 30129 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154))).map Grid.toRows)
private def box30129_6_gram18_run0 : Option (Grid 12) := box30129_6_gram18_run0Rows.map Grid.ofRows
private theorem box30129_6_gram18_run0_eq : (box30129_6_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154)) = box30129_6_gram18_run0 := by decide +kernel

private theorem box30129_6_gram18_run : box30129_6_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154) = box30129_6_gram18_run0 :=
  box30129_6_gram18_run0_eq

private def box30129_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram18_run0 0 0 2 8 (-169125404029473) false).map Grid.toRows)
private def box30129_6_gram18_left : Option (Grid 12) := box30129_6_gram18_leftRows.map Grid.ofRows
private theorem box30129_6_gram18_left_eq : splitChild? row30129Orientation.signs box30129_6_gram18_run0 0 0 2 8 (-169125404029473) false = box30129_6_gram18_left := by decide +kernel

private def box30129_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram18_run0 0 0 2 8 (-169125404029473) true).map Grid.toRows)
private def box30129_6_gram18_right : Option (Grid 12) := box30129_6_gram18_rightRows.map Grid.ofRows
private theorem box30129_6_gram18_right_eq : splitChild? row30129Orientation.signs box30129_6_gram18_run0 0 0 2 8 (-169125404029473) true = box30129_6_gram18_right := by decide +kernel

private theorem box30129_6_gram19_run : box30129_6_gram18_left.bind (run row30129Orientation.signs 0 0x0) = box30129_6_gram18_left :=
  run_from_zero row30129Orientation.signs 0 box30129_6_gram18_left

private def box30129_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram18_left 0 0 5 8 (-110862914038572) false).map Grid.toRows)
private def box30129_6_gram19_left : Option (Grid 12) := box30129_6_gram19_leftRows.map Grid.ofRows
private theorem box30129_6_gram19_left_eq : splitChild? row30129Orientation.signs box30129_6_gram18_left 0 0 5 8 (-110862914038572) false = box30129_6_gram19_left := by decide +kernel

private def box30129_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram18_left 0 0 5 8 (-110862914038572) true).map Grid.toRows)
private def box30129_6_gram19_right : Option (Grid 12) := box30129_6_gram19_rightRows.map Grid.ofRows
private theorem box30129_6_gram19_right_eq : splitChild? row30129Orientation.signs box30129_6_gram18_left 0 0 5 8 (-110862914038572) true = box30129_6_gram19_right := by decide +kernel

private def box30129_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram19_left.bind (run row30129Orientation.signs 32 0x85a6a685856286b165b161206085805250b15081b0628062b05280526032321050213120321081b521b521baa2b8b1a686b5a1b5ba85a685a285b26565826152b1a685ba61baa6b8a6b586b5ba85658286526152614285ba21ba64b842b8b2a886b5a1b5ba85a28565828652425185ba21ba86b5ba85a285b265b1946582865285bab5a8ba85b485b185))).map Grid.toRows)
private def box30129_6_gram20_run0 : Option (Grid 12) := box30129_6_gram20_run0Rows.map Grid.ofRows
private theorem box30129_6_gram20_run0_eq : (box30129_6_gram19_left.bind (run row30129Orientation.signs 32 0x85a6a685856286b165b161206085805250b15081b0628062b05280526032321050213120321081b521b521baa2b8b1a686b5a1b5ba85a685a285b26565826152b1a685ba61baa6b8a6b586b5ba85658286526152614285ba21ba64b842b8b2a886b5a1b5ba85a28565828652425185ba21ba86b5ba85a285b265b1946582865285bab5a8ba85b485b185)) = box30129_6_gram20_run0 := by decide +kernel

private def box30129_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram20_run0.bind (run row30129Orientation.signs 32 0x85a6a685856286b165b161206085805250b15081b0628062b05280526032321050213120321081b521b521baa2b8b1a686b5a1b5ba85a685a285b26565826152b1a685ba61baa6b8a6b5))).map Grid.toRows)
private def box30129_6_gram20_run32 : Option (Grid 12) := box30129_6_gram20_run32Rows.map Grid.ofRows
private theorem box30129_6_gram20_run32_eq : (box30129_6_gram20_run0.bind (run row30129Orientation.signs 32 0x85a6a685856286b165b161206085805250b15081b0628062b05280526032321050213120321081b521b521baa2b8b1a686b5a1b5ba85a685a285b26565826152b1a685ba61baa6b8a6b5)) = box30129_6_gram20_run32 := by decide +kernel

private def box30129_6_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram20_run32.bind (run row30129Orientation.signs 5 0x85a6a685856286b165b1))).map Grid.toRows)
private def box30129_6_gram20_run64 : Option (Grid 12) := box30129_6_gram20_run64Rows.map Grid.ofRows
private theorem box30129_6_gram20_run64_eq : (box30129_6_gram20_run32.bind (run row30129Orientation.signs 5 0x85a6a685856286b165b1)) = box30129_6_gram20_run64 := by decide +kernel

private theorem box30129_6_gram20_run : box30129_6_gram19_left.bind (run row30129Orientation.signs 69 0x85a6a685856286b165b161206085805250b15081b0628062b05280526032321050213120321081b521b521baa2b8b1a686b5a1b5ba85a685a285b26565826152b1a685ba61baa6b8a6b586b5ba85658286526152614285ba21ba64b842b8b2a886b5a1b5ba85a28565828652425185ba21ba86b5ba85a285b265b1946582865285bab5a8ba85b485b185) = box30129_6_gram20_run64 :=
  run_from_eq row30129Orientation.signs 32 37 0x85a6a685856286b165b161206085805250b15081b0628062b05280526032321050213120321081b521b521baa2b8b1a686b5a1b5ba85a685a285b26565826152b1a685ba61baa6b8a6b586b5ba85658286526152614285ba21ba64b842b8b2a886b5a1b5ba85a28565828652425185ba21ba86b5ba85a285b265b1946582865285bab5a8ba85b485b185 box30129_6_gram20_run0_eq (run_from_eq row30129Orientation.signs 32 5 0x85a6a685856286b165b161206085805250b15081b0628062b05280526032321050213120321081b521b521baa2b8b1a686b5a1b5ba85a685a285b26565826152b1a685ba61baa6b8a6b5 box30129_6_gram20_run32_eq (box30129_6_gram20_run64_eq))

def box30129_6_gram20 : Tree 12 := .close 69 0x85a6a685856286b165b161206085805250b15081b0628062b05280526032321050213120321081b521b521baa2b8b1a686b5a1b5ba85a685a285b26565826152b1a685ba61baa6b8a6b586b5ba85658286526152614285ba21ba64b842b8b2a886b5a1b5ba85a28565828652425185ba21ba86b5ba85a285b265b1946582865285bab5a8ba85b485b185
private theorem box30129_6_gram20_checked : box30129_6_gram20.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram20_run (by decide +kernel)

private def box30129_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram19_right.bind (run row30129Orientation.signs 2 0xba85b185))).map Grid.toRows)
private def box30129_6_gram21_run0 : Option (Grid 12) := box30129_6_gram21_run0Rows.map Grid.ofRows
private theorem box30129_6_gram21_run0_eq : (box30129_6_gram19_right.bind (run row30129Orientation.signs 2 0xba85b185)) = box30129_6_gram21_run0 := by decide +kernel

private theorem box30129_6_gram21_run : box30129_6_gram19_right.bind (run row30129Orientation.signs 2 0xba85b185) = box30129_6_gram21_run0 :=
  box30129_6_gram21_run0_eq

private def box30129_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram21_run0 0 0 4 5 (92715742484436) false).map Grid.toRows)
private def box30129_6_gram21_left : Option (Grid 12) := box30129_6_gram21_leftRows.map Grid.ofRows
private theorem box30129_6_gram21_left_eq : splitChild? row30129Orientation.signs box30129_6_gram21_run0 0 0 4 5 (92715742484436) false = box30129_6_gram21_left := by decide +kernel

private def box30129_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram21_run0 0 0 4 5 (92715742484436) true).map Grid.toRows)
private def box30129_6_gram21_right : Option (Grid 12) := box30129_6_gram21_rightRows.map Grid.ofRows
private theorem box30129_6_gram21_right_eq : splitChild? row30129Orientation.signs box30129_6_gram21_run0 0 0 4 5 (92715742484436) true = box30129_6_gram21_right := by decide +kernel

private def box30129_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram21_left.bind (run row30129Orientation.signs 8 0x658286b56582865286b5915465828652))).map Grid.toRows)
private def box30129_6_gram22_run0 : Option (Grid 12) := box30129_6_gram22_run0Rows.map Grid.ofRows
private theorem box30129_6_gram22_run0_eq : (box30129_6_gram21_left.bind (run row30129Orientation.signs 8 0x658286b56582865286b5915465828652)) = box30129_6_gram22_run0 := by decide +kernel

private theorem box30129_6_gram22_run : box30129_6_gram21_left.bind (run row30129Orientation.signs 8 0x658286b56582865286b5915465828652) = box30129_6_gram22_run0 :=
  box30129_6_gram22_run0_eq

private def box30129_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram22_run0 0 0 2 8 (-187749669258258) false).map Grid.toRows)
private def box30129_6_gram22_left : Option (Grid 12) := box30129_6_gram22_leftRows.map Grid.ofRows
private theorem box30129_6_gram22_left_eq : splitChild? row30129Orientation.signs box30129_6_gram22_run0 0 0 2 8 (-187749669258258) false = box30129_6_gram22_left := by decide +kernel

private def box30129_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram22_run0 0 0 2 8 (-187749669258258) true).map Grid.toRows)
private def box30129_6_gram22_right : Option (Grid 12) := box30129_6_gram22_rightRows.map Grid.ofRows
private theorem box30129_6_gram22_right_eq : splitChild? row30129Orientation.signs box30129_6_gram22_run0 0 0 2 8 (-187749669258258) true = box30129_6_gram22_right := by decide +kernel

private def box30129_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram22_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_6_gram23_run0 : Option (Grid 12) := box30129_6_gram23_run0Rows.map Grid.ofRows
private theorem box30129_6_gram23_run0_eq : (box30129_6_gram22_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_6_gram23_run0 := by decide +kernel

private theorem box30129_6_gram23_run : box30129_6_gram22_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_6_gram23_run0 :=
  box30129_6_gram23_run0_eq

def box30129_6_gram23 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_6_gram23_checked : box30129_6_gram23.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram23_run (by decide +kernel)

private def box30129_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram22_right.bind (run row30129Orientation.signs 32 0x61b881b6b1a6a685b19481646154b49264b842b8b2a8b28686b5a285b4656582856286526152645161bab1a686b5819498649854658285628652615261424251a6b864b886b5a68564852194a6826582865242b8b28686b5b2856582))).map Grid.toRows)
private def box30129_6_gram24_run0 : Option (Grid 12) := box30129_6_gram24_run0Rows.map Grid.ofRows
private theorem box30129_6_gram24_run0_eq : (box30129_6_gram22_right.bind (run row30129Orientation.signs 32 0x61b881b6b1a6a685b19481646154b49264b842b8b2a8b28686b5a285b4656582856286526152645161bab1a686b5819498649854658285628652615261424251a6b864b886b5a68564852194a6826582865242b8b28686b5b2856582)) = box30129_6_gram24_run0 := by decide +kernel

private def box30129_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram24_run0.bind (run row30129Orientation.signs 14 0x61b881b6b1a6a685b19481646154b49264b842b8b2a8b28686b5a285))).map Grid.toRows)
private def box30129_6_gram24_run32 : Option (Grid 12) := box30129_6_gram24_run32Rows.map Grid.ofRows
private theorem box30129_6_gram24_run32_eq : (box30129_6_gram24_run0.bind (run row30129Orientation.signs 14 0x61b881b6b1a6a685b19481646154b49264b842b8b2a8b28686b5a285)) = box30129_6_gram24_run32 := by decide +kernel

private theorem box30129_6_gram24_run : box30129_6_gram22_right.bind (run row30129Orientation.signs 46 0x61b881b6b1a6a685b19481646154b49264b842b8b2a8b28686b5a285b4656582856286526152645161bab1a686b5819498649854658285628652615261424251a6b864b886b5a68564852194a6826582865242b8b28686b5b2856582) = box30129_6_gram24_run32 :=
  run_from_eq row30129Orientation.signs 32 14 0x61b881b6b1a6a685b19481646154b49264b842b8b2a8b28686b5a285b4656582856286526152645161bab1a686b5819498649854658285628652615261424251a6b864b886b5a68564852194a6826582865242b8b28686b5b2856582 box30129_6_gram24_run0_eq (box30129_6_gram24_run32_eq)

def box30129_6_gram24 : Tree 12 := .close 46 0x61b881b6b1a6a685b19481646154b49264b842b8b2a8b28686b5a285b4656582856286526152645161bab1a686b5819498649854658285628652615261424251a6b864b886b5a68564852194a6826582865242b8b28686b5b2856582
private theorem box30129_6_gram24_checked : box30129_6_gram24.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram24_run (by decide +kernel)

def box30129_6_gram22 : Tree 12 := .split 8 0x658286b56582865286b5915465828652 2 8 (-187749669258258) box30129_6_gram23 box30129_6_gram24
private theorem box30129_6_gram22_checked : box30129_6_gram22.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram22_run box30129_6_gram22_left_eq box30129_6_gram22_right_eq box30129_6_gram23_checked box30129_6_gram24_checked

private def box30129_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram21_right.bind (run row30129Orientation.signs 12 0x86b565828652a6b886b5b19465828652b485915465828652))).map Grid.toRows)
private def box30129_6_gram25_run0 : Option (Grid 12) := box30129_6_gram25_run0Rows.map Grid.ofRows
private theorem box30129_6_gram25_run0_eq : (box30129_6_gram21_right.bind (run row30129Orientation.signs 12 0x86b565828652a6b886b5b19465828652b485915465828652)) = box30129_6_gram25_run0 := by decide +kernel

private theorem box30129_6_gram25_run : box30129_6_gram21_right.bind (run row30129Orientation.signs 12 0x86b565828652a6b886b5b19465828652b485915465828652) = box30129_6_gram25_run0 :=
  box30129_6_gram25_run0_eq

private def box30129_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram25_run0 0 0 2 8 (-187749669258258) false).map Grid.toRows)
private def box30129_6_gram25_left : Option (Grid 12) := box30129_6_gram25_leftRows.map Grid.ofRows
private theorem box30129_6_gram25_left_eq : splitChild? row30129Orientation.signs box30129_6_gram25_run0 0 0 2 8 (-187749669258258) false = box30129_6_gram25_left := by decide +kernel

private def box30129_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram25_run0 0 0 2 8 (-187749669258258) true).map Grid.toRows)
private def box30129_6_gram25_right : Option (Grid 12) := box30129_6_gram25_rightRows.map Grid.ofRows
private theorem box30129_6_gram25_right_eq : splitChild? row30129Orientation.signs box30129_6_gram25_run0 0 0 2 8 (-187749669258258) true = box30129_6_gram25_right := by decide +kernel

private def box30129_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram25_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_6_gram26_run0 : Option (Grid 12) := box30129_6_gram26_run0Rows.map Grid.ofRows
private theorem box30129_6_gram26_run0_eq : (box30129_6_gram25_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_6_gram26_run0 := by decide +kernel

private theorem box30129_6_gram26_run : box30129_6_gram25_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_6_gram26_run0 :=
  box30129_6_gram26_run0_eq

def box30129_6_gram26 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_6_gram26_checked : box30129_6_gram26.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram26_run (by decide +kernel)

private def box30129_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram25_right.bind (run row30129Orientation.signs 23 0x86b5b561654161baa6b864b8b1a686b5a685a6826582865261526142425121ba64b842b8b2a8b28686b5a2856582))).map Grid.toRows)
private def box30129_6_gram27_run0 : Option (Grid 12) := box30129_6_gram27_run0Rows.map Grid.ofRows
private theorem box30129_6_gram27_run0_eq : (box30129_6_gram25_right.bind (run row30129Orientation.signs 23 0x86b5b561654161baa6b864b8b1a686b5a685a6826582865261526142425121ba64b842b8b2a8b28686b5a2856582)) = box30129_6_gram27_run0 := by decide +kernel

private theorem box30129_6_gram27_run : box30129_6_gram25_right.bind (run row30129Orientation.signs 23 0x86b5b561654161baa6b864b8b1a686b5a685a6826582865261526142425121ba64b842b8b2a8b28686b5a2856582) = box30129_6_gram27_run0 :=
  box30129_6_gram27_run0_eq

def box30129_6_gram27 : Tree 12 := .close 23 0x86b5b561654161baa6b864b8b1a686b5a685a6826582865261526142425121ba64b842b8b2a8b28686b5a2856582
private theorem box30129_6_gram27_checked : box30129_6_gram27.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram27_run (by decide +kernel)

def box30129_6_gram25 : Tree 12 := .split 12 0x86b565828652a6b886b5b19465828652b485915465828652 2 8 (-187749669258258) box30129_6_gram26 box30129_6_gram27
private theorem box30129_6_gram25_checked : box30129_6_gram25.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram25_run box30129_6_gram25_left_eq box30129_6_gram25_right_eq box30129_6_gram26_checked box30129_6_gram27_checked

def box30129_6_gram21 : Tree 12 := .split 2 0xba85b185 4 5 (92715742484436) box30129_6_gram22 box30129_6_gram25
private theorem box30129_6_gram21_checked : box30129_6_gram21.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram21_run box30129_6_gram21_left_eq box30129_6_gram21_right_eq box30129_6_gram22_checked box30129_6_gram25_checked

def box30129_6_gram19 : Tree 12 := .split 0 0x0 5 8 (-110862914038572) box30129_6_gram20 box30129_6_gram21
private theorem box30129_6_gram19_checked : box30129_6_gram19.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram19_run box30129_6_gram19_left_eq box30129_6_gram19_right_eq box30129_6_gram20_checked box30129_6_gram21_checked

private def box30129_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram18_right.bind (run row30129Orientation.signs 5 0x4251219442b8b2656582))).map Grid.toRows)
private def box30129_6_gram28_run0 : Option (Grid 12) := box30129_6_gram28_run0Rows.map Grid.ofRows
private theorem box30129_6_gram28_run0_eq : (box30129_6_gram18_right.bind (run row30129Orientation.signs 5 0x4251219442b8b2656582)) = box30129_6_gram28_run0 := by decide +kernel

private theorem box30129_6_gram28_run : box30129_6_gram18_right.bind (run row30129Orientation.signs 5 0x4251219442b8b2656582) = box30129_6_gram28_run0 :=
  box30129_6_gram28_run0_eq

private def box30129_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram28_run0 0 0 5 8 (-110862914038572) false).map Grid.toRows)
private def box30129_6_gram28_left : Option (Grid 12) := box30129_6_gram28_leftRows.map Grid.ofRows
private theorem box30129_6_gram28_left_eq : splitChild? row30129Orientation.signs box30129_6_gram28_run0 0 0 5 8 (-110862914038572) false = box30129_6_gram28_left := by decide +kernel

private def box30129_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram28_run0 0 0 5 8 (-110862914038572) true).map Grid.toRows)
private def box30129_6_gram28_right : Option (Grid 12) := box30129_6_gram28_rightRows.map Grid.ofRows
private theorem box30129_6_gram28_right_eq : splitChild? row30129Orientation.signs box30129_6_gram28_run0 0 0 5 8 (-110862914038572) true = box30129_6_gram28_right := by decide +kernel

private def box30129_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram28_left.bind (run row30129Orientation.signs 32 0x504150214021217021507120721042b872a57195a285b2655074716370634062605240527642754250b1b25172a57195b165b065756472646582b06261526052504250b164517230312042b886b564b561b5765470636582b06240626152b0526032b2515021321085ba42b886b564b521b5ba85a285b265765465826451b2513120321085ba61baa6b586b521b5ba85b265658261526142312085ba21ba86b564b5a1b5ba85a285b2656582425185ba64b842b886b5ba85b265b1942194658285ba42b8b5a8b2a8ba85b485a285b185))).map Grid.toRows)
private def box30129_6_gram29_run0 : Option (Grid 12) := box30129_6_gram29_run0Rows.map Grid.ofRows
private theorem box30129_6_gram29_run0_eq : (box30129_6_gram28_left.bind (run row30129Orientation.signs 32 0x504150214021217021507120721042b872a57195a285b2655074716370634062605240527642754250b1b25172a57195b165b065756472646582b06261526052504250b164517230312042b886b564b561b5765470636582b06240626152b0526032b2515021321085ba42b886b564b521b5ba85a285b265765465826451b2513120321085ba61baa6b586b521b5ba85b265658261526142312085ba21ba86b564b5a1b5ba85a285b2656582425185ba64b842b886b5ba85b265b1942194658285ba42b8b5a8b2a8ba85b485a285b185)) = box30129_6_gram29_run0 := by decide +kernel

private def box30129_6_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram29_run0.bind (run row30129Orientation.signs 32 0x504150214021217021507120721042b872a57195a285b2655074716370634062605240527642754250b1b25172a57195b165b065756472646582b06261526052504250b164517230312042b886b564b561b5765470636582b06240626152b0526032b2515021321085ba42b886b564b521b5ba85a285b265765465826451b2513120321085ba61baa6b586b521b5ba85))).map Grid.toRows)
private def box30129_6_gram29_run32 : Option (Grid 12) := box30129_6_gram29_run32Rows.map Grid.ofRows
private theorem box30129_6_gram29_run32_eq : (box30129_6_gram29_run0.bind (run row30129Orientation.signs 32 0x504150214021217021507120721042b872a57195a285b2655074716370634062605240527642754250b1b25172a57195b165b065756472646582b06261526052504250b164517230312042b886b564b561b5765470636582b06240626152b0526032b2515021321085ba42b886b564b521b5ba85a285b265765465826451b2513120321085ba61baa6b586b521b5ba85)) = box30129_6_gram29_run32 := by decide +kernel

private def box30129_6_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram29_run32.bind (run row30129Orientation.signs 32 0x504150214021217021507120721042b872a57195a285b2655074716370634062605240527642754250b1b25172a57195b165b065756472646582b06261526052504250b164517230312042b886b564b5))).map Grid.toRows)
private def box30129_6_gram29_run64 : Option (Grid 12) := box30129_6_gram29_run64Rows.map Grid.ofRows
private theorem box30129_6_gram29_run64_eq : (box30129_6_gram29_run32.bind (run row30129Orientation.signs 32 0x504150214021217021507120721042b872a57195a285b2655074716370634062605240527642754250b1b25172a57195b165b065756472646582b06261526052504250b164517230312042b886b564b5)) = box30129_6_gram29_run64 := by decide +kernel

private def box30129_6_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram29_run64.bind (run row30129Orientation.signs 8 0x504150214021217021507120721042b8))).map Grid.toRows)
private def box30129_6_gram29_run96 : Option (Grid 12) := box30129_6_gram29_run96Rows.map Grid.ofRows
private theorem box30129_6_gram29_run96_eq : (box30129_6_gram29_run64.bind (run row30129Orientation.signs 8 0x504150214021217021507120721042b8)) = box30129_6_gram29_run96 := by decide +kernel

private theorem box30129_6_gram29_run : box30129_6_gram28_left.bind (run row30129Orientation.signs 104 0x504150214021217021507120721042b872a57195a285b2655074716370634062605240527642754250b1b25172a57195b165b065756472646582b06261526052504250b164517230312042b886b564b561b5765470636582b06240626152b0526032b2515021321085ba42b886b564b521b5ba85a285b265765465826451b2513120321085ba61baa6b586b521b5ba85b265658261526142312085ba21ba86b564b5a1b5ba85a285b2656582425185ba64b842b886b5ba85b265b1942194658285ba42b8b5a8b2a8ba85b485a285b185) = box30129_6_gram29_run96 :=
  run_from_eq row30129Orientation.signs 32 72 0x504150214021217021507120721042b872a57195a285b2655074716370634062605240527642754250b1b25172a57195b165b065756472646582b06261526052504250b164517230312042b886b564b561b5765470636582b06240626152b0526032b2515021321085ba42b886b564b521b5ba85a285b265765465826451b2513120321085ba61baa6b586b521b5ba85b265658261526142312085ba21ba86b564b5a1b5ba85a285b2656582425185ba64b842b886b5ba85b265b1942194658285ba42b8b5a8b2a8ba85b485a285b185 box30129_6_gram29_run0_eq (run_from_eq row30129Orientation.signs 32 40 0x504150214021217021507120721042b872a57195a285b2655074716370634062605240527642754250b1b25172a57195b165b065756472646582b06261526052504250b164517230312042b886b564b561b5765470636582b06240626152b0526032b2515021321085ba42b886b564b521b5ba85a285b265765465826451b2513120321085ba61baa6b586b521b5ba85 box30129_6_gram29_run32_eq (run_from_eq row30129Orientation.signs 32 8 0x504150214021217021507120721042b872a57195a285b2655074716370634062605240527642754250b1b25172a57195b165b065756472646582b06261526052504250b164517230312042b886b564b5 box30129_6_gram29_run64_eq (box30129_6_gram29_run96_eq)))

def box30129_6_gram29 : Tree 12 := .close 104 0x504150214021217021507120721042b872a57195a285b2655074716370634062605240527642754250b1b25172a57195b165b065756472646582b06261526052504250b164517230312042b886b564b561b5765470636582b06240626152b0526032b2515021321085ba42b886b564b521b5ba85a285b265765465826451b2513120321085ba61baa6b586b521b5ba85b265658261526142312085ba21ba86b564b5a1b5ba85a285b2656582425185ba64b842b886b5ba85b265b1942194658285ba42b8b5a8b2a8ba85b485a285b185
private theorem box30129_6_gram29_checked : box30129_6_gram29.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram29_run (by decide +kernel)

private def box30129_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram28_right.bind (run row30129Orientation.signs 11 0x86b5219464b842b8a6b5ba85b285b185b26565828652))).map Grid.toRows)
private def box30129_6_gram30_run0 : Option (Grid 12) := box30129_6_gram30_run0Rows.map Grid.ofRows
private theorem box30129_6_gram30_run0_eq : (box30129_6_gram28_right.bind (run row30129Orientation.signs 11 0x86b5219464b842b8a6b5ba85b285b185b26565828652)) = box30129_6_gram30_run0 := by decide +kernel

private theorem box30129_6_gram30_run : box30129_6_gram28_right.bind (run row30129Orientation.signs 11 0x86b5219464b842b8a6b5ba85b285b185b26565828652) = box30129_6_gram30_run0 :=
  box30129_6_gram30_run0_eq

private def box30129_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram30_run0 0 0 4 5 (92715742484436) false).map Grid.toRows)
private def box30129_6_gram30_left : Option (Grid 12) := box30129_6_gram30_leftRows.map Grid.ofRows
private theorem box30129_6_gram30_left_eq : splitChild? row30129Orientation.signs box30129_6_gram30_run0 0 0 4 5 (92715742484436) false = box30129_6_gram30_left := by decide +kernel

private def box30129_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram30_run0 0 0 4 5 (92715742484436) true).map Grid.toRows)
private def box30129_6_gram30_right : Option (Grid 12) := box30129_6_gram30_rightRows.map Grid.ofRows
private theorem box30129_6_gram30_right_eq : splitChild? row30129Orientation.signs box30129_6_gram30_run0 0 0 4 5 (92715742484436) true = box30129_6_gram30_right := by decide +kernel

private def box30129_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram30_left.bind (run row30129Orientation.signs 9 0x86b5658286b5719575949154215465824251))).map Grid.toRows)
private def box30129_6_gram31_run0 : Option (Grid 12) := box30129_6_gram31_run0Rows.map Grid.ofRows
private theorem box30129_6_gram31_run0_eq : (box30129_6_gram30_left.bind (run row30129Orientation.signs 9 0x86b5658286b5719575949154215465824251)) = box30129_6_gram31_run0 := by decide +kernel

private theorem box30129_6_gram31_run : box30129_6_gram30_left.bind (run row30129Orientation.signs 9 0x86b5658286b5719575949154215465824251) = box30129_6_gram31_run0 :=
  box30129_6_gram31_run0_eq

private def box30129_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram31_run0 0 0 2 8 (-150501138800688) false).map Grid.toRows)
private def box30129_6_gram31_left : Option (Grid 12) := box30129_6_gram31_leftRows.map Grid.ofRows
private theorem box30129_6_gram31_left_eq : splitChild? row30129Orientation.signs box30129_6_gram31_run0 0 0 2 8 (-150501138800688) false = box30129_6_gram31_left := by decide +kernel

private def box30129_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram31_run0 0 0 2 8 (-150501138800688) true).map Grid.toRows)
private def box30129_6_gram31_right : Option (Grid 12) := box30129_6_gram31_rightRows.map Grid.ofRows
private theorem box30129_6_gram31_right_eq : splitChild? row30129Orientation.signs box30129_6_gram31_run0 0 0 2 8 (-150501138800688) true = box30129_6_gram31_right := by decide +kernel

private def box30129_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram31_left.bind (run row30129Orientation.signs 32 0x7085806570638052605287a1506150417195a16540657564816471646073716360858165765461546582806261528052645150213120321061ba64b8b1a686b5a685215465826152a6b842b886b5b28565828652))).map Grid.toRows)
private def box30129_6_gram32_run0 : Option (Grid 12) := box30129_6_gram32_run0Rows.map Grid.ofRows
private theorem box30129_6_gram32_run0_eq : (box30129_6_gram31_left.bind (run row30129Orientation.signs 32 0x7085806570638052605287a1506150417195a16540657564816471646073716360858165765461546582806261528052645150213120321061ba64b8b1a686b5a685215465826152a6b842b886b5b28565828652)) = box30129_6_gram32_run0 := by decide +kernel

private def box30129_6_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram32_run0.bind (run row30129Orientation.signs 10 0x7085806570638052605287a1506150417195a165))).map Grid.toRows)
private def box30129_6_gram32_run32 : Option (Grid 12) := box30129_6_gram32_run32Rows.map Grid.ofRows
private theorem box30129_6_gram32_run32_eq : (box30129_6_gram32_run0.bind (run row30129Orientation.signs 10 0x7085806570638052605287a1506150417195a165)) = box30129_6_gram32_run32 := by decide +kernel

private theorem box30129_6_gram32_run : box30129_6_gram31_left.bind (run row30129Orientation.signs 42 0x7085806570638052605287a1506150417195a16540657564816471646073716360858165765461546582806261528052645150213120321061ba64b8b1a686b5a685215465826152a6b842b886b5b28565828652) = box30129_6_gram32_run32 :=
  run_from_eq row30129Orientation.signs 32 10 0x7085806570638052605287a1506150417195a16540657564816471646073716360858165765461546582806261528052645150213120321061ba64b8b1a686b5a685215465826152a6b842b886b5b28565828652 box30129_6_gram32_run0_eq (box30129_6_gram32_run32_eq)

def box30129_6_gram32 : Tree 12 := .close 42 0x7085806570638052605287a1506150417195a16540657564816471646073716360858165765461546582806261528052645150213120321061ba64b8b1a686b5a685215465826152a6b842b886b5b28565828652
private theorem box30129_6_gram32_checked : box30129_6_gram32.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram32_run (by decide +kernel)

private def box30129_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram31_right.bind (run row30129Orientation.signs 32 0x506460734062605240527642504270415041723071207210321064b57254706365824062605250213120321042b886b564b56485b265b29476542154658242b8b2a886b564b572a56485a285b2656582))).map Grid.toRows)
private def box30129_6_gram33_run0 : Option (Grid 12) := box30129_6_gram33_run0Rows.map Grid.ofRows
private theorem box30129_6_gram33_run0_eq : (box30129_6_gram31_right.bind (run row30129Orientation.signs 32 0x506460734062605240527642504270415041723071207210321064b57254706365824062605250213120321042b886b564b56485b265b29476542154658242b8b2a886b564b572a56485a285b2656582)) = box30129_6_gram33_run0 := by decide +kernel

private def box30129_6_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram33_run0.bind (run row30129Orientation.signs 8 0x50646073406260524052764250427041))).map Grid.toRows)
private def box30129_6_gram33_run32 : Option (Grid 12) := box30129_6_gram33_run32Rows.map Grid.ofRows
private theorem box30129_6_gram33_run32_eq : (box30129_6_gram33_run0.bind (run row30129Orientation.signs 8 0x50646073406260524052764250427041)) = box30129_6_gram33_run32 := by decide +kernel

private theorem box30129_6_gram33_run : box30129_6_gram31_right.bind (run row30129Orientation.signs 40 0x506460734062605240527642504270415041723071207210321064b57254706365824062605250213120321042b886b564b56485b265b29476542154658242b8b2a886b564b572a56485a285b2656582) = box30129_6_gram33_run32 :=
  run_from_eq row30129Orientation.signs 32 8 0x506460734062605240527642504270415041723071207210321064b57254706365824062605250213120321042b886b564b56485b265b29476542154658242b8b2a886b564b572a56485a285b2656582 box30129_6_gram33_run0_eq (box30129_6_gram33_run32_eq)

def box30129_6_gram33 : Tree 12 := .close 40 0x506460734062605240527642504270415041723071207210321064b57254706365824062605250213120321042b886b564b56485b265b29476542154658242b8b2a886b564b572a56485a285b2656582
private theorem box30129_6_gram33_checked : box30129_6_gram33.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram33_run (by decide +kernel)

def box30129_6_gram31 : Tree 12 := .split 9 0x86b5658286b5719575949154215465824251 2 8 (-150501138800688) box30129_6_gram32 box30129_6_gram33
private theorem box30129_6_gram31_checked : box30129_6_gram31.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram31_run box30129_6_gram31_left_eq box30129_6_gram31_right_eq box30129_6_gram32_checked box30129_6_gram33_checked

private def box30129_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram30_right.bind (run row30129Orientation.signs 31 0x42b8b294219442b8b29442b886b5b265b294658242b886b5b265b2946582615242b886b564b581b5b265b294b194658242b886b5b485b265915465824251))).map Grid.toRows)
private def box30129_6_gram34_run0 : Option (Grid 12) := box30129_6_gram34_run0Rows.map Grid.ofRows
private theorem box30129_6_gram34_run0_eq : (box30129_6_gram30_right.bind (run row30129Orientation.signs 31 0x42b8b294219442b8b29442b886b5b265b294658242b886b5b265b2946582615242b886b564b581b5b265b294b194658242b886b5b485b265915465824251)) = box30129_6_gram34_run0 := by decide +kernel

private theorem box30129_6_gram34_run : box30129_6_gram30_right.bind (run row30129Orientation.signs 31 0x42b8b294219442b8b29442b886b5b265b294658242b886b5b265b2946582615242b886b564b581b5b265b294b194658242b886b5b485b265915465824251) = box30129_6_gram34_run0 :=
  box30129_6_gram34_run0_eq

private def box30129_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram34_run0 0 0 2 8 (-150501138800688) false).map Grid.toRows)
private def box30129_6_gram34_left : Option (Grid 12) := box30129_6_gram34_leftRows.map Grid.ofRows
private theorem box30129_6_gram34_left_eq : splitChild? row30129Orientation.signs box30129_6_gram34_run0 0 0 2 8 (-150501138800688) false = box30129_6_gram34_left := by decide +kernel

private def box30129_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram34_run0 0 0 2 8 (-150501138800688) true).map Grid.toRows)
private def box30129_6_gram34_right : Option (Grid 12) := box30129_6_gram34_rightRows.map Grid.ofRows
private theorem box30129_6_gram34_right_eq : splitChild? row30129Orientation.signs box30129_6_gram34_run0 0 0 2 8 (-150501138800688) true = box30129_6_gram34_right := by decide +kernel

private def box30129_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram34_left.bind (run row30129Orientation.signs 20 0xb8618651854161b881b686b561b5b165816465826152645161baa6b864b886b5a685658286526142))).map Grid.toRows)
private def box30129_6_gram35_run0 : Option (Grid 12) := box30129_6_gram35_run0Rows.map Grid.ofRows
private theorem box30129_6_gram35_run0_eq : (box30129_6_gram34_left.bind (run row30129Orientation.signs 20 0xb8618651854161b881b686b561b5b165816465826152645161baa6b864b886b5a685658286526142)) = box30129_6_gram35_run0 := by decide +kernel

private theorem box30129_6_gram35_run : box30129_6_gram34_left.bind (run row30129Orientation.signs 20 0xb8618651854161b881b686b561b5b165816465826152645161baa6b864b886b5a685658286526142) = box30129_6_gram35_run0 :=
  box30129_6_gram35_run0_eq

def box30129_6_gram35 : Tree 12 := .close 20 0xb8618651854161b881b686b561b5b165816465826152645161baa6b864b886b5a685658286526142
private theorem box30129_6_gram35_checked : box30129_6_gram35.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram35_run (by decide +kernel)

private def box30129_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram34_right.bind (run row30129Orientation.signs 32 0x704171b07180b120741071957564b05470636582b0628062406280526052874250424051504142b886b564b572a56485b265b2947564765465824062605250424051502142b886b564b56485a285b265b29465825042))).map Grid.toRows)
private def box30129_6_gram36_run0 : Option (Grid 12) := box30129_6_gram36_run0Rows.map Grid.ofRows
private theorem box30129_6_gram36_run0_eq : (box30129_6_gram34_right.bind (run row30129Orientation.signs 32 0x704171b07180b120741071957564b05470636582b0628062406280526052874250424051504142b886b564b572a56485b265b2947564765465824062605250424051502142b886b564b56485a285b265b29465825042)) = box30129_6_gram36_run0 := by decide +kernel

private def box30129_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram36_run0.bind (run row30129Orientation.signs 11 0x704171b07180b120741071957564b05470636582b062))).map Grid.toRows)
private def box30129_6_gram36_run32 : Option (Grid 12) := box30129_6_gram36_run32Rows.map Grid.ofRows
private theorem box30129_6_gram36_run32_eq : (box30129_6_gram36_run0.bind (run row30129Orientation.signs 11 0x704171b07180b120741071957564b05470636582b062)) = box30129_6_gram36_run32 := by decide +kernel

private theorem box30129_6_gram36_run : box30129_6_gram34_right.bind (run row30129Orientation.signs 43 0x704171b07180b120741071957564b05470636582b0628062406280526052874250424051504142b886b564b572a56485b265b2947564765465824062605250424051502142b886b564b56485a285b265b29465825042) = box30129_6_gram36_run32 :=
  run_from_eq row30129Orientation.signs 32 11 0x704171b07180b120741071957564b05470636582b0628062406280526052874250424051504142b886b564b572a56485b265b2947564765465824062605250424051502142b886b564b56485a285b265b29465825042 box30129_6_gram36_run0_eq (box30129_6_gram36_run32_eq)

def box30129_6_gram36 : Tree 12 := .close 43 0x704171b07180b120741071957564b05470636582b0628062406280526052874250424051504142b886b564b572a56485b265b2947564765465824062605250424051502142b886b564b56485a285b265b29465825042
private theorem box30129_6_gram36_checked : box30129_6_gram36.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram36_run (by decide +kernel)

def box30129_6_gram34 : Tree 12 := .split 31 0x42b8b294219442b8b29442b886b5b265b294658242b886b5b265b2946582615242b886b564b581b5b265b294b194658242b886b5b485b265915465824251 2 8 (-150501138800688) box30129_6_gram35 box30129_6_gram36
private theorem box30129_6_gram34_checked : box30129_6_gram34.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram34_run box30129_6_gram34_left_eq box30129_6_gram34_right_eq box30129_6_gram35_checked box30129_6_gram36_checked

def box30129_6_gram30 : Tree 12 := .split 11 0x86b5219464b842b8a6b5ba85b285b185b26565828652 4 5 (92715742484436) box30129_6_gram31 box30129_6_gram34
private theorem box30129_6_gram30_checked : box30129_6_gram30.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram30_run box30129_6_gram30_left_eq box30129_6_gram30_right_eq box30129_6_gram31_checked box30129_6_gram34_checked

def box30129_6_gram28 : Tree 12 := .split 5 0x4251219442b8b2656582 5 8 (-110862914038572) box30129_6_gram29 box30129_6_gram30
private theorem box30129_6_gram28_checked : box30129_6_gram28.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram28_run box30129_6_gram28_left_eq box30129_6_gram28_right_eq box30129_6_gram29_checked box30129_6_gram30_checked

def box30129_6_gram18 : Tree 12 := .split 3 0xb194b4859154 2 8 (-169125404029473) box30129_6_gram19 box30129_6_gram28
theorem box30129_6_gram18_checked : box30129_6_gram18.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram18_run box30129_6_gram18_left_eq box30129_6_gram18_right_eq box30129_6_gram19_checked box30129_6_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
