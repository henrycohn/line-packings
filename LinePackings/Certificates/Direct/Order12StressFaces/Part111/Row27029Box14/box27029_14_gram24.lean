module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box14.Bounds

/-! # Gram checks for row 27029 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram23_left.bind (run row27029Orientation.signs 2 0xa053a3b8))).map Grid.toRows)
private def box27029_14_gram24_run0 : Option (Grid 12) := box27029_14_gram24_run0Rows.map Grid.ofRows
private theorem box27029_14_gram24_run0_eq : (box27029_14_gram23_left.bind (run row27029Orientation.signs 2 0xa053a3b8)) = box27029_14_gram24_run0 := by decide +kernel

private theorem box27029_14_gram24_run : box27029_14_gram23_left.bind (run row27029Orientation.signs 2 0xa053a3b8) = box27029_14_gram24_run0 :=
  box27029_14_gram24_run0_eq

private def box27029_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram24_run0 0 0 1 11 (107768652374049) false).map Grid.toRows)
private def box27029_14_gram24_left : Option (Grid 12) := box27029_14_gram24_leftRows.map Grid.ofRows
private theorem box27029_14_gram24_left_eq : splitChild? row27029Orientation.signs box27029_14_gram24_run0 0 0 1 11 (107768652374049) false = box27029_14_gram24_left := by decide +kernel

private def box27029_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram24_run0 0 0 1 11 (107768652374049) true).map Grid.toRows)
private def box27029_14_gram24_right : Option (Grid 12) := box27029_14_gram24_rightRows.map Grid.ofRows
private theorem box27029_14_gram24_right_eq : splitChild? row27029Orientation.signs box27029_14_gram24_run0 0 0 1 11 (107768652374049) true = box27029_14_gram24_right := by decide +kernel

private def box27029_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram24_left.bind (run row27029Orientation.signs 2 0xa051a1b5))).map Grid.toRows)
private def box27029_14_gram25_run0 : Option (Grid 12) := box27029_14_gram25_run0Rows.map Grid.ofRows
private theorem box27029_14_gram25_run0_eq : (box27029_14_gram24_left.bind (run row27029Orientation.signs 2 0xa051a1b5)) = box27029_14_gram25_run0 := by decide +kernel

private theorem box27029_14_gram25_run : box27029_14_gram24_left.bind (run row27029Orientation.signs 2 0xa051a1b5) = box27029_14_gram25_run0 :=
  box27029_14_gram25_run0_eq

private def box27029_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram25_run0 0 0 3 11 (-79062393365612) false).map Grid.toRows)
private def box27029_14_gram25_left : Option (Grid 12) := box27029_14_gram25_leftRows.map Grid.ofRows
private theorem box27029_14_gram25_left_eq : splitChild? row27029Orientation.signs box27029_14_gram25_run0 0 0 3 11 (-79062393365612) false = box27029_14_gram25_left := by decide +kernel

private def box27029_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram25_run0 0 0 3 11 (-79062393365612) true).map Grid.toRows)
private def box27029_14_gram25_right : Option (Grid 12) := box27029_14_gram25_rightRows.map Grid.ofRows
private theorem box27029_14_gram25_right_eq : splitChild? row27029Orientation.signs box27029_14_gram25_run0 0 0 3 11 (-79062393365612) true = box27029_14_gram25_right := by decide +kernel

private def box27029_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram25_left.bind (run row27029Orientation.signs 2 0xa053a3b8))).map Grid.toRows)
private def box27029_14_gram26_run0 : Option (Grid 12) := box27029_14_gram26_run0Rows.map Grid.ofRows
private theorem box27029_14_gram26_run0_eq : (box27029_14_gram25_left.bind (run row27029Orientation.signs 2 0xa053a3b8)) = box27029_14_gram26_run0 := by decide +kernel

private theorem box27029_14_gram26_run : box27029_14_gram25_left.bind (run row27029Orientation.signs 2 0xa053a3b8) = box27029_14_gram26_run0 :=
  box27029_14_gram26_run0_eq

private def box27029_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram26_run0 0 0 1 11 (97612575437203) false).map Grid.toRows)
private def box27029_14_gram26_left : Option (Grid 12) := box27029_14_gram26_leftRows.map Grid.ofRows
private theorem box27029_14_gram26_left_eq : splitChild? row27029Orientation.signs box27029_14_gram26_run0 0 0 1 11 (97612575437203) false = box27029_14_gram26_left := by decide +kernel

private def box27029_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram26_run0 0 0 1 11 (97612575437203) true).map Grid.toRows)
private def box27029_14_gram26_right : Option (Grid 12) := box27029_14_gram26_rightRows.map Grid.ofRows
private theorem box27029_14_gram26_right_eq : splitChild? row27029Orientation.signs box27029_14_gram26_run0 0 0 1 11 (97612575437203) true = box27029_14_gram26_right := by decide +kernel

private def box27029_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram26_left.bind (run row27029Orientation.signs 32 0xa053a043a031503153a773a5a3b4b3a4a4b3b4a3a3b873b8ba75a3b4b4a3b783b75373a5ba75a3b4a4b3b751a34171a5a4b3a14350b1a341a4b884b3b041b431b4a0a053a0b1b451b0515041543173b8a1b553b1b781b751b031))).map Grid.toRows)
private def box27029_14_gram27_run0 : Option (Grid 12) := box27029_14_gram27_run0Rows.map Grid.ofRows
private theorem box27029_14_gram27_run0_eq : (box27029_14_gram26_left.bind (run row27029Orientation.signs 32 0xa053a043a031503153a773a5a3b4b3a4a4b3b4a3a3b873b8ba75a3b4b4a3b783b75373a5ba75a3b4a4b3b751a34171a5a4b3a14350b1a341a4b884b3b041b431b4a0a053a0b1b451b0515041543173b8a1b553b1b781b751b031)) = box27029_14_gram27_run0 := by decide +kernel

private def box27029_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram27_run0.bind (run row27029Orientation.signs 13 0xa053a043a031503153a773a5a3b4b3a4a4b3b4a3a3b873b8ba75))).map Grid.toRows)
private def box27029_14_gram27_run32 : Option (Grid 12) := box27029_14_gram27_run32Rows.map Grid.ofRows
private theorem box27029_14_gram27_run32_eq : (box27029_14_gram27_run0.bind (run row27029Orientation.signs 13 0xa053a043a031503153a773a5a3b4b3a4a4b3b4a3a3b873b8ba75)) = box27029_14_gram27_run32 := by decide +kernel

private theorem box27029_14_gram27_run : box27029_14_gram26_left.bind (run row27029Orientation.signs 45 0xa053a043a031503153a773a5a3b4b3a4a4b3b4a3a3b873b8ba75a3b4b4a3b783b75373a5ba75a3b4a4b3b751a34171a5a4b3a14350b1a341a4b884b3b041b431b4a0a053a0b1b451b0515041543173b8a1b553b1b781b751b031) = box27029_14_gram27_run32 :=
  run_from_eq row27029Orientation.signs 32 13 0xa053a043a031503153a773a5a3b4b3a4a4b3b4a3a3b873b8ba75a3b4b4a3b783b75373a5ba75a3b4a4b3b751a34171a5a4b3a14350b1a341a4b884b3b041b431b4a0a053a0b1b451b0515041543173b8a1b553b1b781b751b031 box27029_14_gram27_run0_eq (box27029_14_gram27_run32_eq)

def box27029_14_gram27 : Tree 12 := .close 45 0xa053a043a031503153a773a5a3b4b3a4a4b3b4a3a3b873b8ba75a3b4b4a3b783b75373a5ba75a3b4a4b3b751a34171a5a4b3a14350b1a341a4b884b3b041b431b4a0a053a0b1b451b0515041543173b8a1b553b1b781b751b031
private theorem box27029_14_gram27_checked : box27029_14_gram27.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram27_run (by decide +kernel)

private def box27029_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram26_right.bind (run row27029Orientation.signs 4 0xa0b150b1b051b031))).map Grid.toRows)
private def box27029_14_gram28_run0 : Option (Grid 12) := box27029_14_gram28_run0Rows.map Grid.ofRows
private theorem box27029_14_gram28_run0_eq : (box27029_14_gram26_right.bind (run row27029Orientation.signs 4 0xa0b150b1b051b031)) = box27029_14_gram28_run0 := by decide +kernel

private theorem box27029_14_gram28_run : box27029_14_gram26_right.bind (run row27029Orientation.signs 4 0xa0b150b1b051b031) = box27029_14_gram28_run0 :=
  box27029_14_gram28_run0_eq

private def box27029_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram28_run0 0 0 3 11 (-87443065216762) false).map Grid.toRows)
private def box27029_14_gram28_left : Option (Grid 12) := box27029_14_gram28_leftRows.map Grid.ofRows
private theorem box27029_14_gram28_left_eq : splitChild? row27029Orientation.signs box27029_14_gram28_run0 0 0 3 11 (-87443065216762) false = box27029_14_gram28_left := by decide +kernel

private def box27029_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram28_run0 0 0 3 11 (-87443065216762) true).map Grid.toRows)
private def box27029_14_gram28_right : Option (Grid 12) := box27029_14_gram28_rightRows.map Grid.ofRows
private theorem box27029_14_gram28_right_eq : splitChild? row27029Orientation.signs box27029_14_gram28_run0 0 0 3 11 (-87443065216762) true = box27029_14_gram28_right := by decide +kernel

private def box27029_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram28_left.bind (run row27029Orientation.signs 13 0xb1a5ba43a143a341a1b5ba43a341a4b0b4a0a3b8b483b043b431))).map Grid.toRows)
private def box27029_14_gram29_run0 : Option (Grid 12) := box27029_14_gram29_run0Rows.map Grid.ofRows
private theorem box27029_14_gram29_run0_eq : (box27029_14_gram28_left.bind (run row27029Orientation.signs 13 0xb1a5ba43a143a341a1b5ba43a341a4b0b4a0a3b8b483b043b431)) = box27029_14_gram29_run0 := by decide +kernel

private theorem box27029_14_gram29_run : box27029_14_gram28_left.bind (run row27029Orientation.signs 13 0xb1a5ba43a143a341a1b5ba43a341a4b0b4a0a3b8b483b043b431) = box27029_14_gram29_run0 :=
  box27029_14_gram29_run0_eq

def box27029_14_gram29 : Tree 12 := .close 13 0xb1a5ba43a143a341a1b5ba43a341a4b0b4a0a3b8b483b043b431
private theorem box27029_14_gram29_checked : box27029_14_gram29.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram29_run (by decide +kernel)

private def box27029_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram28_right.bind (run row27029Orientation.signs 18 0x10a3a143a043a0b1a341a4b8a1b584b3ba43b043b431a4b0b410a3b8b053a05353b1b431))).map Grid.toRows)
private def box27029_14_gram30_run0 : Option (Grid 12) := box27029_14_gram30_run0Rows.map Grid.ofRows
private theorem box27029_14_gram30_run0_eq : (box27029_14_gram28_right.bind (run row27029Orientation.signs 18 0x10a3a143a043a0b1a341a4b8a1b584b3ba43b043b431a4b0b410a3b8b053a05353b1b431)) = box27029_14_gram30_run0 := by decide +kernel

private theorem box27029_14_gram30_run : box27029_14_gram28_right.bind (run row27029Orientation.signs 18 0x10a3a143a043a0b1a341a4b8a1b584b3ba43b043b431a4b0b410a3b8b053a05353b1b431) = box27029_14_gram30_run0 :=
  box27029_14_gram30_run0_eq

def box27029_14_gram30 : Tree 12 := .close 18 0x10a3a143a043a0b1a341a4b8a1b584b3ba43b043b431a4b0b410a3b8b053a05353b1b431
private theorem box27029_14_gram30_checked : box27029_14_gram30.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram30_run (by decide +kernel)

def box27029_14_gram28 : Tree 12 := .split 4 0xa0b150b1b051b031 3 11 (-87443065216762) box27029_14_gram29 box27029_14_gram30
private theorem box27029_14_gram28_checked : box27029_14_gram28.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram28_run box27029_14_gram28_left_eq box27029_14_gram28_right_eq box27029_14_gram29_checked box27029_14_gram30_checked

def box27029_14_gram26 : Tree 12 := .split 2 0xa053a3b8 1 11 (97612575437203) box27029_14_gram27 box27029_14_gram28
private theorem box27029_14_gram26_checked : box27029_14_gram26.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram26_run box27029_14_gram26_left_eq box27029_14_gram26_right_eq box27029_14_gram27_checked box27029_14_gram28_checked

private theorem box27029_14_gram31_run : box27029_14_gram25_right.bind (run row27029Orientation.signs 0 0x0) = box27029_14_gram25_right :=
  run_from_zero row27029Orientation.signs 0 box27029_14_gram25_right

private def box27029_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram25_right 0 0 1 11 (97612575437203) false).map Grid.toRows)
private def box27029_14_gram31_left : Option (Grid 12) := box27029_14_gram31_leftRows.map Grid.ofRows
private theorem box27029_14_gram31_left_eq : splitChild? row27029Orientation.signs box27029_14_gram25_right 0 0 1 11 (97612575437203) false = box27029_14_gram31_left := by decide +kernel

private def box27029_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram25_right 0 0 1 11 (97612575437203) true).map Grid.toRows)
private def box27029_14_gram31_right : Option (Grid 12) := box27029_14_gram31_rightRows.map Grid.ofRows
private theorem box27029_14_gram31_right_eq : splitChild? row27029Orientation.signs box27029_14_gram25_right 0 0 1 11 (97612575437203) true = box27029_14_gram31_right := by decide +kernel

private def box27029_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram31_left.bind (run row27029Orientation.signs 32 0x5041502154909540213052a73295935495a3a25390629352502154a021305410321060b4a394a094905495a392539062935232b1502121b0321064a9b29660b4a6b3b9a395a3b953925321b0321064a9b296a3b493549254a6b3b9a395a39253a0b1ba75a175a3b463b49354b7514251a341423121b05410321095ba64a9a4b8a3b871b5ba7593b484b354b1b781b2514251b431502121b0b41081b3b253605253b150b1b751b451b031))).map Grid.toRows)
private def box27029_14_gram32_run0 : Option (Grid 12) := box27029_14_gram32_run0Rows.map Grid.ofRows
private theorem box27029_14_gram32_run0_eq : (box27029_14_gram31_left.bind (run row27029Orientation.signs 32 0x5041502154909540213052a73295935495a3a25390629352502154a021305410321060b4a394a094905495a392539062935232b1502121b0321064a9b29660b4a6b3b9a395a3b953925321b0321064a9b296a3b493549254a6b3b9a395a39253a0b1ba75a175a3b463b49354b7514251a341423121b05410321095ba64a9a4b8a3b871b5ba7593b484b354b1b781b2514251b431502121b0b41081b3b253605253b150b1b751b451b031)) = box27029_14_gram32_run0 := by decide +kernel

private def box27029_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram32_run0.bind (run row27029Orientation.signs 32 0x5041502154909540213052a73295935495a3a25390629352502154a021305410321060b4a394a094905495a392539062935232b1502121b0321064a9b29660b4a6b3b9a395a3b953925321b0321064a9b296a3b493549254a6b3b9a395a39253a0b1ba75a175a3b463b4))).map Grid.toRows)
private def box27029_14_gram32_run32 : Option (Grid 12) := box27029_14_gram32_run32Rows.map Grid.ofRows
private theorem box27029_14_gram32_run32_eq : (box27029_14_gram32_run0.bind (run row27029Orientation.signs 32 0x5041502154909540213052a73295935495a3a25390629352502154a021305410321060b4a394a094905495a392539062935232b1502121b0321064a9b29660b4a6b3b9a395a3b953925321b0321064a9b296a3b493549254a6b3b9a395a39253a0b1ba75a175a3b463b4)) = box27029_14_gram32_run32 := by decide +kernel

private def box27029_14_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram32_run32.bind (run row27029Orientation.signs 21 0x5041502154909540213052a73295935495a3a25390629352502154a021305410321060b4a394a0949054))).map Grid.toRows)
private def box27029_14_gram32_run64 : Option (Grid 12) := box27029_14_gram32_run64Rows.map Grid.ofRows
private theorem box27029_14_gram32_run64_eq : (box27029_14_gram32_run32.bind (run row27029Orientation.signs 21 0x5041502154909540213052a73295935495a3a25390629352502154a021305410321060b4a394a0949054)) = box27029_14_gram32_run64 := by decide +kernel

private theorem box27029_14_gram32_run : box27029_14_gram31_left.bind (run row27029Orientation.signs 85 0x5041502154909540213052a73295935495a3a25390629352502154a021305410321060b4a394a094905495a392539062935232b1502121b0321064a9b29660b4a6b3b9a395a3b953925321b0321064a9b296a3b493549254a6b3b9a395a39253a0b1ba75a175a3b463b49354b7514251a341423121b05410321095ba64a9a4b8a3b871b5ba7593b484b354b1b781b2514251b431502121b0b41081b3b253605253b150b1b751b451b031) = box27029_14_gram32_run64 :=
  run_from_eq row27029Orientation.signs 32 53 0x5041502154909540213052a73295935495a3a25390629352502154a021305410321060b4a394a094905495a392539062935232b1502121b0321064a9b29660b4a6b3b9a395a3b953925321b0321064a9b296a3b493549254a6b3b9a395a39253a0b1ba75a175a3b463b49354b7514251a341423121b05410321095ba64a9a4b8a3b871b5ba7593b484b354b1b781b2514251b431502121b0b41081b3b253605253b150b1b751b451b031 box27029_14_gram32_run0_eq (run_from_eq row27029Orientation.signs 32 21 0x5041502154909540213052a73295935495a3a25390629352502154a021305410321060b4a394a094905495a392539062935232b1502121b0321064a9b29660b4a6b3b9a395a3b953925321b0321064a9b296a3b493549254a6b3b9a395a39253a0b1ba75a175a3b463b4 box27029_14_gram32_run32_eq (box27029_14_gram32_run64_eq))

def box27029_14_gram32 : Tree 12 := .close 85 0x5041502154909540213052a73295935495a3a25390629352502154a021305410321060b4a394a094905495a392539062935232b1502121b0321064a9b29660b4a6b3b9a395a3b953925321b0321064a9b296a3b493549254a6b3b9a395a39253a0b1ba75a175a3b463b49354b7514251a341423121b05410321095ba64a9a4b8a3b871b5ba7593b484b354b1b781b2514251b431502121b0b41081b3b253605253b150b1b751b451b031
private theorem box27029_14_gram32_checked : box27029_14_gram32.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram32_run (by decide +kernel)

private def box27029_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram31_right.bind (run row27029Orientation.signs 32 0x73b873a5a3b463b4b75364a973a5ba75a3b4b75373a5ba75a3b4b75373a5ba75a3b485b1b781a341a4b885b771b5ba75b78181b3814384b3b431b410b03153b1b051b431))).map Grid.toRows)
private def box27029_14_gram33_run0 : Option (Grid 12) := box27029_14_gram33_run0Rows.map Grid.ofRows
private theorem box27029_14_gram33_run0_eq : (box27029_14_gram31_right.bind (run row27029Orientation.signs 32 0x73b873a5a3b463b4b75364a973a5ba75a3b4b75373a5ba75a3b4b75373a5ba75a3b485b1b781a341a4b885b771b5ba75b78181b3814384b3b431b410b03153b1b051b431)) = box27029_14_gram33_run0 := by decide +kernel

private def box27029_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram33_run0.bind (run row27029Orientation.signs 2 0x73b873a5))).map Grid.toRows)
private def box27029_14_gram33_run32 : Option (Grid 12) := box27029_14_gram33_run32Rows.map Grid.ofRows
private theorem box27029_14_gram33_run32_eq : (box27029_14_gram33_run0.bind (run row27029Orientation.signs 2 0x73b873a5)) = box27029_14_gram33_run32 := by decide +kernel

private theorem box27029_14_gram33_run : box27029_14_gram31_right.bind (run row27029Orientation.signs 34 0x73b873a5a3b463b4b75364a973a5ba75a3b4b75373a5ba75a3b4b75373a5ba75a3b485b1b781a341a4b885b771b5ba75b78181b3814384b3b431b410b03153b1b051b431) = box27029_14_gram33_run32 :=
  run_from_eq row27029Orientation.signs 32 2 0x73b873a5a3b463b4b75364a973a5ba75a3b4b75373a5ba75a3b4b75373a5ba75a3b485b1b781a341a4b885b771b5ba75b78181b3814384b3b431b410b03153b1b051b431 box27029_14_gram33_run0_eq (box27029_14_gram33_run32_eq)

private def box27029_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram33_run32 0 0 3 11 (-70681721514462) false).map Grid.toRows)
private def box27029_14_gram33_left : Option (Grid 12) := box27029_14_gram33_leftRows.map Grid.ofRows
private theorem box27029_14_gram33_left_eq : splitChild? row27029Orientation.signs box27029_14_gram33_run32 0 0 3 11 (-70681721514462) false = box27029_14_gram33_left := by decide +kernel

private def box27029_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram33_run32 0 0 3 11 (-70681721514462) true).map Grid.toRows)
private def box27029_14_gram33_right : Option (Grid 12) := box27029_14_gram33_rightRows.map Grid.ofRows
private theorem box27029_14_gram33_right_eq : splitChild? row27029Orientation.signs box27029_14_gram33_run32 0 0 3 11 (-70681721514462) true = box27029_14_gram33_right := by decide +kernel

private def box27029_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram33_left.bind (run row27029Orientation.signs 11 0xba43a3b8ba75a875a3b4a8b385b3b783b75353b1b431))).map Grid.toRows)
private def box27029_14_gram34_run0 : Option (Grid 12) := box27029_14_gram34_run0Rows.map Grid.ofRows
private theorem box27029_14_gram34_run0_eq : (box27029_14_gram33_left.bind (run row27029Orientation.signs 11 0xba43a3b8ba75a875a3b4a8b385b3b783b75353b1b431)) = box27029_14_gram34_run0 := by decide +kernel

private theorem box27029_14_gram34_run : box27029_14_gram33_left.bind (run row27029Orientation.signs 11 0xba43a3b8ba75a875a3b4a8b385b3b783b75353b1b431) = box27029_14_gram34_run0 :=
  box27029_14_gram34_run0_eq

def box27029_14_gram34 : Tree 12 := .close 11 0xba43a3b8ba75a875a3b4a8b385b3b783b75353b1b431
private theorem box27029_14_gram34_checked : box27029_14_gram34.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram34_run (by decide +kernel)

private def box27029_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram33_right.bind (run row27029Orientation.signs 32 0x5094905495a354a390629352923121303210a3b83295ba75a3b460b493a491a4a8b3a4b395a3b783ba5321b064a9a3b873a5ba75a875a3b493b4a6b385b354b3b783b25353b150b1b431b031))).map Grid.toRows)
private def box27029_14_gram35_run0 : Option (Grid 12) := box27029_14_gram35_run0Rows.map Grid.ofRows
private theorem box27029_14_gram35_run0_eq : (box27029_14_gram33_right.bind (run row27029Orientation.signs 32 0x5094905495a354a390629352923121303210a3b83295ba75a3b460b493a491a4a8b3a4b395a3b783ba5321b064a9a3b873a5ba75a875a3b493b4a6b385b354b3b783b25353b150b1b431b031)) = box27029_14_gram35_run0 := by decide +kernel

private def box27029_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram35_run0.bind (run row27029Orientation.signs 6 0x5094905495a354a390629352))).map Grid.toRows)
private def box27029_14_gram35_run32 : Option (Grid 12) := box27029_14_gram35_run32Rows.map Grid.ofRows
private theorem box27029_14_gram35_run32_eq : (box27029_14_gram35_run0.bind (run row27029Orientation.signs 6 0x5094905495a354a390629352)) = box27029_14_gram35_run32 := by decide +kernel

private theorem box27029_14_gram35_run : box27029_14_gram33_right.bind (run row27029Orientation.signs 38 0x5094905495a354a390629352923121303210a3b83295ba75a3b460b493a491a4a8b3a4b395a3b783ba5321b064a9a3b873a5ba75a875a3b493b4a6b385b354b3b783b25353b150b1b431b031) = box27029_14_gram35_run32 :=
  run_from_eq row27029Orientation.signs 32 6 0x5094905495a354a390629352923121303210a3b83295ba75a3b460b493a491a4a8b3a4b395a3b783ba5321b064a9a3b873a5ba75a875a3b493b4a6b385b354b3b783b25353b150b1b431b031 box27029_14_gram35_run0_eq (box27029_14_gram35_run32_eq)

def box27029_14_gram35 : Tree 12 := .close 38 0x5094905495a354a390629352923121303210a3b83295ba75a3b460b493a491a4a8b3a4b395a3b783ba5321b064a9a3b873a5ba75a875a3b493b4a6b385b354b3b783b25353b150b1b431b031
private theorem box27029_14_gram35_checked : box27029_14_gram35.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram35_run (by decide +kernel)

def box27029_14_gram33 : Tree 12 := .split 34 0x73b873a5a3b463b4b75364a973a5ba75a3b4b75373a5ba75a3b4b75373a5ba75a3b485b1b781a341a4b885b771b5ba75b78181b3814384b3b431b410b03153b1b051b431 3 11 (-70681721514462) box27029_14_gram34 box27029_14_gram35
private theorem box27029_14_gram33_checked : box27029_14_gram33.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram33_run box27029_14_gram33_left_eq box27029_14_gram33_right_eq box27029_14_gram34_checked box27029_14_gram35_checked

def box27029_14_gram31 : Tree 12 := .split 0 0x0 1 11 (97612575437203) box27029_14_gram32 box27029_14_gram33
private theorem box27029_14_gram31_checked : box27029_14_gram31.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram31_run box27029_14_gram31_left_eq box27029_14_gram31_right_eq box27029_14_gram32_checked box27029_14_gram33_checked

def box27029_14_gram25 : Tree 12 := .split 2 0xa051a1b5 3 11 (-79062393365612) box27029_14_gram26 box27029_14_gram31
private theorem box27029_14_gram25_checked : box27029_14_gram25.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram25_run box27029_14_gram25_left_eq box27029_14_gram25_right_eq box27029_14_gram26_checked box27029_14_gram31_checked

private def box27029_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram24_right.bind (run row27029Orientation.signs 2 0xb781b051))).map Grid.toRows)
private def box27029_14_gram36_run0 : Option (Grid 12) := box27029_14_gram36_run0Rows.map Grid.ofRows
private theorem box27029_14_gram36_run0_eq : (box27029_14_gram24_right.bind (run row27029Orientation.signs 2 0xb781b051)) = box27029_14_gram36_run0 := by decide +kernel

private theorem box27029_14_gram36_run : box27029_14_gram24_right.bind (run row27029Orientation.signs 2 0xb781b051) = box27029_14_gram36_run0 :=
  box27029_14_gram36_run0_eq

private def box27029_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram36_run0 0 0 3 11 (-79062393365612) false).map Grid.toRows)
private def box27029_14_gram36_left : Option (Grid 12) := box27029_14_gram36_leftRows.map Grid.ofRows
private theorem box27029_14_gram36_left_eq : splitChild? row27029Orientation.signs box27029_14_gram36_run0 0 0 3 11 (-79062393365612) false = box27029_14_gram36_left := by decide +kernel

private def box27029_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram36_run0 0 0 3 11 (-79062393365612) true).map Grid.toRows)
private def box27029_14_gram36_right : Option (Grid 12) := box27029_14_gram36_rightRows.map Grid.ofRows
private theorem box27029_14_gram36_right_eq : splitChild? row27029Orientation.signs box27029_14_gram36_run0 0 0 3 11 (-79062393365612) true = box27029_14_gram36_right := by decide +kernel

private def box27029_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram36_left.bind (run row27029Orientation.signs 8 0xa4b0a053a0515410a3b850b1b431b031))).map Grid.toRows)
private def box27029_14_gram37_run0 : Option (Grid 12) := box27029_14_gram37_run0Rows.map Grid.ofRows
private theorem box27029_14_gram37_run0_eq : (box27029_14_gram36_left.bind (run row27029Orientation.signs 8 0xa4b0a053a0515410a3b850b1b431b031)) = box27029_14_gram37_run0 := by decide +kernel

private theorem box27029_14_gram37_run : box27029_14_gram36_left.bind (run row27029Orientation.signs 8 0xa4b0a053a0515410a3b850b1b431b031) = box27029_14_gram37_run0 :=
  box27029_14_gram37_run0_eq

private def box27029_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram37_run0 0 0 1 11 (117924729310895) false).map Grid.toRows)
private def box27029_14_gram37_left : Option (Grid 12) := box27029_14_gram37_leftRows.map Grid.ofRows
private theorem box27029_14_gram37_left_eq : splitChild? row27029Orientation.signs box27029_14_gram37_run0 0 0 1 11 (117924729310895) false = box27029_14_gram37_left := by decide +kernel

private def box27029_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram37_run0 0 0 1 11 (117924729310895) true).map Grid.toRows)
private def box27029_14_gram37_right : Option (Grid 12) := box27029_14_gram37_rightRows.map Grid.ofRows
private theorem box27029_14_gram37_right_eq : splitChild? row27029Orientation.signs box27029_14_gram37_run0 0 0 1 11 (117924729310895) true = box27029_14_gram37_right := by decide +kernel

private def box27029_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram37_left.bind (run row27029Orientation.signs 9 0xb451a341a4b05410a1b550b1b451b431b031))).map Grid.toRows)
private def box27029_14_gram38_run0 : Option (Grid 12) := box27029_14_gram38_run0Rows.map Grid.ofRows
private theorem box27029_14_gram38_run0_eq : (box27029_14_gram37_left.bind (run row27029Orientation.signs 9 0xb451a341a4b05410a1b550b1b451b431b031)) = box27029_14_gram38_run0 := by decide +kernel

private theorem box27029_14_gram38_run : box27029_14_gram37_left.bind (run row27029Orientation.signs 9 0xb451a341a4b05410a1b550b1b451b431b031) = box27029_14_gram38_run0 :=
  box27029_14_gram38_run0_eq

private def box27029_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram38_run0 0 0 3 11 (-87443065216762) false).map Grid.toRows)
private def box27029_14_gram38_left : Option (Grid 12) := box27029_14_gram38_leftRows.map Grid.ofRows
private theorem box27029_14_gram38_left_eq : splitChild? row27029Orientation.signs box27029_14_gram38_run0 0 0 3 11 (-87443065216762) false = box27029_14_gram38_left := by decide +kernel

private def box27029_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram38_run0 0 0 3 11 (-87443065216762) true).map Grid.toRows)
private def box27029_14_gram38_right : Option (Grid 12) := box27029_14_gram38_rightRows.map Grid.ofRows
private theorem box27029_14_gram38_right_eq : splitChild? row27029Orientation.signs box27029_14_gram38_run0 0 0 3 11 (-87443065216762) true = box27029_14_gram38_right := by decide +kernel

private def box27029_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram38_left.bind (run row27029Orientation.signs 12 0xa143a341a4b0b4a0a140a3b8b4a8a0b4a4b384b3b043b431))).map Grid.toRows)
private def box27029_14_gram39_run0 : Option (Grid 12) := box27029_14_gram39_run0Rows.map Grid.ofRows
private theorem box27029_14_gram39_run0_eq : (box27029_14_gram38_left.bind (run row27029Orientation.signs 12 0xa143a341a4b0b4a0a140a3b8b4a8a0b4a4b384b3b043b431)) = box27029_14_gram39_run0 := by decide +kernel

private theorem box27029_14_gram39_run : box27029_14_gram38_left.bind (run row27029Orientation.signs 12 0xa143a341a4b0b4a0a140a3b8b4a8a0b4a4b384b3b043b431) = box27029_14_gram39_run0 :=
  box27029_14_gram39_run0_eq

def box27029_14_gram39 : Tree 12 := .close 12 0xa143a341a4b0b4a0a140a3b8b4a8a0b4a4b384b3b043b431
private theorem box27029_14_gram39_checked : box27029_14_gram39.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram39_run (by decide +kernel)

private def box27029_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram38_right.bind (run row27029Orientation.signs 15 0xb076b7a5ba43b451a341a1405410a4b350b1a341a0b4a4b3b053b043b431))).map Grid.toRows)
private def box27029_14_gram40_run0 : Option (Grid 12) := box27029_14_gram40_run0Rows.map Grid.ofRows
private theorem box27029_14_gram40_run0_eq : (box27029_14_gram38_right.bind (run row27029Orientation.signs 15 0xb076b7a5ba43b451a341a1405410a4b350b1a341a0b4a4b3b053b043b431)) = box27029_14_gram40_run0 := by decide +kernel

private theorem box27029_14_gram40_run : box27029_14_gram38_right.bind (run row27029Orientation.signs 15 0xb076b7a5ba43b451a341a1405410a4b350b1a341a0b4a4b3b053b043b431) = box27029_14_gram40_run0 :=
  box27029_14_gram40_run0_eq

def box27029_14_gram40 : Tree 12 := .close 15 0xb076b7a5ba43b451a341a1405410a4b350b1a341a0b4a4b3b053b043b431
private theorem box27029_14_gram40_checked : box27029_14_gram40.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram40_run (by decide +kernel)

def box27029_14_gram38 : Tree 12 := .split 9 0xb451a341a4b05410a1b550b1b451b431b031 3 11 (-87443065216762) box27029_14_gram39 box27029_14_gram40
private theorem box27029_14_gram38_checked : box27029_14_gram38.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram38_run box27029_14_gram38_left_eq box27029_14_gram38_right_eq box27029_14_gram39_checked box27029_14_gram40_checked

private def box27029_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram37_right.bind (run row27029Orientation.signs 8 0xba43a341a4b0b4a0a140a0b4b431b031))).map Grid.toRows)
private def box27029_14_gram41_run0 : Option (Grid 12) := box27029_14_gram41_run0Rows.map Grid.ofRows
private theorem box27029_14_gram41_run0_eq : (box27029_14_gram37_right.bind (run row27029Orientation.signs 8 0xba43a341a4b0b4a0a140a0b4b431b031)) = box27029_14_gram41_run0 := by decide +kernel

private theorem box27029_14_gram41_run : box27029_14_gram37_right.bind (run row27029Orientation.signs 8 0xba43a341a4b0b4a0a140a0b4b431b031) = box27029_14_gram41_run0 :=
  box27029_14_gram41_run0_eq

def box27029_14_gram41 : Tree 12 := .close 8 0xba43a341a4b0b4a0a140a0b4b431b031
private theorem box27029_14_gram41_checked : box27029_14_gram41.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram41_run (by decide +kernel)

def box27029_14_gram37 : Tree 12 := .split 8 0xa4b0a053a0515410a3b850b1b431b031 1 11 (117924729310895) box27029_14_gram38 box27029_14_gram41
private theorem box27029_14_gram37_checked : box27029_14_gram37.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram37_run box27029_14_gram37_left_eq box27029_14_gram37_right_eq box27029_14_gram38_checked box27029_14_gram41_checked

private def box27029_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram36_right.bind (run row27029Orientation.signs 2 0xa051a3b8))).map Grid.toRows)
private def box27029_14_gram42_run0 : Option (Grid 12) := box27029_14_gram42_run0Rows.map Grid.ofRows
private theorem box27029_14_gram42_run0_eq : (box27029_14_gram36_right.bind (run row27029Orientation.signs 2 0xa051a3b8)) = box27029_14_gram42_run0 := by decide +kernel

private theorem box27029_14_gram42_run : box27029_14_gram36_right.bind (run row27029Orientation.signs 2 0xa051a3b8) = box27029_14_gram42_run0 :=
  box27029_14_gram42_run0_eq

private def box27029_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram42_run0 0 0 1 11 (117924729310895) false).map Grid.toRows)
private def box27029_14_gram42_left : Option (Grid 12) := box27029_14_gram42_leftRows.map Grid.ofRows
private theorem box27029_14_gram42_left_eq : splitChild? row27029Orientation.signs box27029_14_gram42_run0 0 0 1 11 (117924729310895) false = box27029_14_gram42_left := by decide +kernel

private def box27029_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram42_run0 0 0 1 11 (117924729310895) true).map Grid.toRows)
private def box27029_14_gram42_right : Option (Grid 12) := box27029_14_gram42_rightRows.map Grid.ofRows
private theorem box27029_14_gram42_right_eq : splitChild? row27029Orientation.signs box27029_14_gram42_run0 0 0 1 11 (117924729310895) true = box27029_14_gram42_right := by decide +kernel

private def box27029_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram42_left.bind (run row27029Orientation.signs 8 0xb410b451b031a1b5b05353b150b1b031))).map Grid.toRows)
private def box27029_14_gram43_run0 : Option (Grid 12) := box27029_14_gram43_run0Rows.map Grid.ofRows
private theorem box27029_14_gram43_run0_eq : (box27029_14_gram42_left.bind (run row27029Orientation.signs 8 0xb410b451b031a1b5b05353b150b1b031)) = box27029_14_gram43_run0 := by decide +kernel

private theorem box27029_14_gram43_run : box27029_14_gram42_left.bind (run row27029Orientation.signs 8 0xb410b451b031a1b5b05353b150b1b031) = box27029_14_gram43_run0 :=
  box27029_14_gram43_run0_eq

private def box27029_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram43_run0 0 0 3 11 (-70681721514462) false).map Grid.toRows)
private def box27029_14_gram43_left : Option (Grid 12) := box27029_14_gram43_leftRows.map Grid.ofRows
private theorem box27029_14_gram43_left_eq : splitChild? row27029Orientation.signs box27029_14_gram43_run0 0 0 3 11 (-70681721514462) false = box27029_14_gram43_left := by decide +kernel

private def box27029_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram43_run0 0 0 3 11 (-70681721514462) true).map Grid.toRows)
private def box27029_14_gram43_right : Option (Grid 12) := box27029_14_gram43_rightRows.map Grid.ofRows
private theorem box27029_14_gram43_right_eq : splitChild? row27029Orientation.signs box27029_14_gram43_run0 0 0 3 11 (-70681721514462) true = box27029_14_gram43_right := by decide +kernel

private def box27029_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram43_left.bind (run row27029Orientation.signs 10 0x73b8b7a573a5a3b4ba43a341a4b8a3b884b3b431))).map Grid.toRows)
private def box27029_14_gram44_run0 : Option (Grid 12) := box27029_14_gram44_run0Rows.map Grid.ofRows
private theorem box27029_14_gram44_run0_eq : (box27029_14_gram43_left.bind (run row27029Orientation.signs 10 0x73b8b7a573a5a3b4ba43a341a4b8a3b884b3b431)) = box27029_14_gram44_run0 := by decide +kernel

private theorem box27029_14_gram44_run : box27029_14_gram43_left.bind (run row27029Orientation.signs 10 0x73b8b7a573a5a3b4ba43a341a4b8a3b884b3b431) = box27029_14_gram44_run0 :=
  box27029_14_gram44_run0_eq

def box27029_14_gram44 : Tree 12 := .close 10 0x73b8b7a573a5a3b4ba43a341a4b8a3b884b3b431
private theorem box27029_14_gram44_checked : box27029_14_gram44.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram44_run (by decide +kernel)

private def box27029_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram43_right.bind (run row27029Orientation.signs 32 0x80a4a084a8b3a4b384b3b4a3a0438043a07270b1a4b8a3b871b5ba75a875a3b485b3b783ba53b753a253a053854173a5a3b4814350b1a4b884b354b353b1b431b031))).map Grid.toRows)
private def box27029_14_gram45_run0 : Option (Grid 12) := box27029_14_gram45_run0Rows.map Grid.ofRows
private theorem box27029_14_gram45_run0_eq : (box27029_14_gram43_right.bind (run row27029Orientation.signs 32 0x80a4a084a8b3a4b384b3b4a3a0438043a07270b1a4b8a3b871b5ba75a875a3b485b3b783ba53b753a253a053854173a5a3b4814350b1a4b884b354b353b1b431b031)) = box27029_14_gram45_run0 := by decide +kernel

private def box27029_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram45_run0.bind (run row27029Orientation.signs 1 0x80a4))).map Grid.toRows)
private def box27029_14_gram45_run32 : Option (Grid 12) := box27029_14_gram45_run32Rows.map Grid.ofRows
private theorem box27029_14_gram45_run32_eq : (box27029_14_gram45_run0.bind (run row27029Orientation.signs 1 0x80a4)) = box27029_14_gram45_run32 := by decide +kernel

private theorem box27029_14_gram45_run : box27029_14_gram43_right.bind (run row27029Orientation.signs 33 0x80a4a084a8b3a4b384b3b4a3a0438043a07270b1a4b8a3b871b5ba75a875a3b485b3b783ba53b753a253a053854173a5a3b4814350b1a4b884b354b353b1b431b031) = box27029_14_gram45_run32 :=
  run_from_eq row27029Orientation.signs 32 1 0x80a4a084a8b3a4b384b3b4a3a0438043a07270b1a4b8a3b871b5ba75a875a3b485b3b783ba53b753a253a053854173a5a3b4814350b1a4b884b354b353b1b431b031 box27029_14_gram45_run0_eq (box27029_14_gram45_run32_eq)

def box27029_14_gram45 : Tree 12 := .close 33 0x80a4a084a8b3a4b384b3b4a3a0438043a07270b1a4b8a3b871b5ba75a875a3b485b3b783ba53b753a253a053854173a5a3b4814350b1a4b884b354b353b1b431b031
private theorem box27029_14_gram45_checked : box27029_14_gram45.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram45_run (by decide +kernel)

def box27029_14_gram43 : Tree 12 := .split 8 0xb410b451b031a1b5b05353b150b1b031 3 11 (-70681721514462) box27029_14_gram44 box27029_14_gram45
private theorem box27029_14_gram43_checked : box27029_14_gram43.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram43_run box27029_14_gram43_left_eq box27029_14_gram43_right_eq box27029_14_gram44_checked box27029_14_gram45_checked

private def box27029_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram42_right.bind (run row27029Orientation.signs 15 0xa4b3a341a4b3a341a175a4b3b451a4b0541071b550b1b781b051b431b031))).map Grid.toRows)
private def box27029_14_gram46_run0 : Option (Grid 12) := box27029_14_gram46_run0Rows.map Grid.ofRows
private theorem box27029_14_gram46_run0_eq : (box27029_14_gram42_right.bind (run row27029Orientation.signs 15 0xa4b3a341a4b3a341a175a4b3b451a4b0541071b550b1b781b051b431b031)) = box27029_14_gram46_run0 := by decide +kernel

private theorem box27029_14_gram46_run : box27029_14_gram42_right.bind (run row27029Orientation.signs 15 0xa4b3a341a4b3a341a175a4b3b451a4b0541071b550b1b781b051b431b031) = box27029_14_gram46_run0 :=
  box27029_14_gram46_run0_eq

private def box27029_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram46_run0 0 0 3 11 (-70681721514462) false).map Grid.toRows)
private def box27029_14_gram46_left : Option (Grid 12) := box27029_14_gram46_leftRows.map Grid.ofRows
private theorem box27029_14_gram46_left_eq : splitChild? row27029Orientation.signs box27029_14_gram46_run0 0 0 3 11 (-70681721514462) false = box27029_14_gram46_left := by decide +kernel

private def box27029_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram46_run0 0 0 3 11 (-70681721514462) true).map Grid.toRows)
private def box27029_14_gram46_right : Option (Grid 12) := box27029_14_gram46_rightRows.map Grid.ofRows
private theorem box27029_14_gram46_right_eq : splitChild? row27029Orientation.signs box27029_14_gram46_run0 0 0 3 11 (-70681721514462) true = box27029_14_gram46_right := by decide +kernel

private def box27029_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram46_left.bind (run row27029Orientation.signs 18 0xa184a4b384b3a1b3b4a3ba83a143a3b4a4b3b451a3415410a3b8a4b350b1a341b431b031))).map Grid.toRows)
private def box27029_14_gram47_run0 : Option (Grid 12) := box27029_14_gram47_run0Rows.map Grid.ofRows
private theorem box27029_14_gram47_run0_eq : (box27029_14_gram46_left.bind (run row27029Orientation.signs 18 0xa184a4b384b3a1b3b4a3ba83a143a3b4a4b3b451a3415410a3b8a4b350b1a341b431b031)) = box27029_14_gram47_run0 := by decide +kernel

private theorem box27029_14_gram47_run : box27029_14_gram46_left.bind (run row27029Orientation.signs 18 0xa184a4b384b3a1b3b4a3ba83a143a3b4a4b3b451a3415410a3b8a4b350b1a341b431b031) = box27029_14_gram47_run0 :=
  box27029_14_gram47_run0_eq

def box27029_14_gram47 : Tree 12 := .close 18 0xa184a4b384b3a1b3b4a3ba83a143a3b4a4b3b451a3415410a3b8a4b350b1a341b431b031
private theorem box27029_14_gram47_checked : box27029_14_gram47.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram47_run (by decide +kernel)

private def box27029_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram46_right.bind (run row27029Orientation.signs 32 0x80a4a084a4b384b3b4a380a3a0438043a072a0b170b1b471704174baa3b8b7a8ba75a3b4a8b3a4b374b3ba83b783a25374b873a5a3b4a4b384b3a341b4313250b410a4b3b031b05350b1b05353b1))).map Grid.toRows)
private def box27029_14_gram48_run0 : Option (Grid 12) := box27029_14_gram48_run0Rows.map Grid.ofRows
private theorem box27029_14_gram48_run0_eq : (box27029_14_gram46_right.bind (run row27029Orientation.signs 32 0x80a4a084a4b384b3b4a380a3a0438043a072a0b170b1b471704174baa3b8b7a8ba75a3b4a8b3a4b374b3ba83b783a25374b873a5a3b4a4b384b3a341b4313250b410a4b3b031b05350b1b05353b1)) = box27029_14_gram48_run0 := by decide +kernel

private def box27029_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram48_run0.bind (run row27029Orientation.signs 7 0x80a4a084a4b384b3b4a380a3a043))).map Grid.toRows)
private def box27029_14_gram48_run32 : Option (Grid 12) := box27029_14_gram48_run32Rows.map Grid.ofRows
private theorem box27029_14_gram48_run32_eq : (box27029_14_gram48_run0.bind (run row27029Orientation.signs 7 0x80a4a084a4b384b3b4a380a3a043)) = box27029_14_gram48_run32 := by decide +kernel

private theorem box27029_14_gram48_run : box27029_14_gram46_right.bind (run row27029Orientation.signs 39 0x80a4a084a4b384b3b4a380a3a0438043a072a0b170b1b471704174baa3b8b7a8ba75a3b4a8b3a4b374b3ba83b783a25374b873a5a3b4a4b384b3a341b4313250b410a4b3b031b05350b1b05353b1) = box27029_14_gram48_run32 :=
  run_from_eq row27029Orientation.signs 32 7 0x80a4a084a4b384b3b4a380a3a0438043a072a0b170b1b471704174baa3b8b7a8ba75a3b4a8b3a4b374b3ba83b783a25374b873a5a3b4a4b384b3a341b4313250b410a4b3b031b05350b1b05353b1 box27029_14_gram48_run0_eq (box27029_14_gram48_run32_eq)

def box27029_14_gram48 : Tree 12 := .close 39 0x80a4a084a4b384b3b4a380a3a0438043a072a0b170b1b471704174baa3b8b7a8ba75a3b4a8b3a4b374b3ba83b783a25374b873a5a3b4a4b384b3a341b4313250b410a4b3b031b05350b1b05353b1
private theorem box27029_14_gram48_checked : box27029_14_gram48.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram48_run (by decide +kernel)

def box27029_14_gram46 : Tree 12 := .split 15 0xa4b3a341a4b3a341a175a4b3b451a4b0541071b550b1b781b051b431b031 3 11 (-70681721514462) box27029_14_gram47 box27029_14_gram48
private theorem box27029_14_gram46_checked : box27029_14_gram46.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram42_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram46_run box27029_14_gram46_left_eq box27029_14_gram46_right_eq box27029_14_gram47_checked box27029_14_gram48_checked

def box27029_14_gram42 : Tree 12 := .split 2 0xa051a3b8 1 11 (117924729310895) box27029_14_gram43 box27029_14_gram46
private theorem box27029_14_gram42_checked : box27029_14_gram42.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram42_run box27029_14_gram42_left_eq box27029_14_gram42_right_eq box27029_14_gram43_checked box27029_14_gram46_checked

def box27029_14_gram36 : Tree 12 := .split 2 0xb781b051 3 11 (-79062393365612) box27029_14_gram37 box27029_14_gram42
private theorem box27029_14_gram36_checked : box27029_14_gram36.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram36_run box27029_14_gram36_left_eq box27029_14_gram36_right_eq box27029_14_gram37_checked box27029_14_gram42_checked

def box27029_14_gram24 : Tree 12 := .split 2 0xa053a3b8 1 11 (107768652374049) box27029_14_gram25 box27029_14_gram36
theorem box27029_14_gram24_checked : box27029_14_gram24.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram24_run box27029_14_gram24_left_eq box27029_14_gram24_right_eq box27029_14_gram25_checked box27029_14_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
