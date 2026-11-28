module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds

/-! # Gram checks for row 18909 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_4_gram36_run : box18909_4_gram20_right.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram20_right :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram20_right

private def box18909_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram20_right 0 0 3 9 (-57618635984804) false).map Grid.toRows)
private def box18909_4_gram36_left : Option (Grid 12) := box18909_4_gram36_leftRows.map Grid.ofRows
private theorem box18909_4_gram36_left_eq : splitChild? row18909Orientation.signs box18909_4_gram20_right 0 0 3 9 (-57618635984804) false = box18909_4_gram36_left := by decide +kernel

private def box18909_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram20_right 0 0 3 9 (-57618635984804) true).map Grid.toRows)
private def box18909_4_gram36_right : Option (Grid 12) := box18909_4_gram36_rightRows.map Grid.ofRows
private theorem box18909_4_gram36_right_eq : splitChild? row18909Orientation.signs box18909_4_gram20_right 0 0 3 9 (-57618635984804) true = box18909_4_gram36_right := by decide +kernel

private def box18909_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram36_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_4_gram37_run0 : Option (Grid 12) := box18909_4_gram37_run0Rows.map Grid.ofRows
private theorem box18909_4_gram37_run0_eq : (box18909_4_gram36_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_4_gram37_run0 := by decide +kernel

private theorem box18909_4_gram37_run : box18909_4_gram36_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_4_gram37_run0 :=
  box18909_4_gram37_run0_eq

private def box18909_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram37_run0 0 0 1 9 (49267977706223) false).map Grid.toRows)
private def box18909_4_gram37_left : Option (Grid 12) := box18909_4_gram37_leftRows.map Grid.ofRows
private theorem box18909_4_gram37_left_eq : splitChild? row18909Orientation.signs box18909_4_gram37_run0 0 0 1 9 (49267977706223) false = box18909_4_gram37_left := by decide +kernel

private def box18909_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram37_run0 0 0 1 9 (49267977706223) true).map Grid.toRows)
private def box18909_4_gram37_right : Option (Grid 12) := box18909_4_gram37_rightRows.map Grid.ofRows
private theorem box18909_4_gram37_right_eq : splitChild? row18909Orientation.signs box18909_4_gram37_run0 0 0 1 9 (49267977706223) true = box18909_4_gram37_right := by decide +kernel

private def box18909_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram37_left.bind (run row18909Orientation.signs 2 0x61947491))).map Grid.toRows)
private def box18909_4_gram38_run0 : Option (Grid 12) := box18909_4_gram38_run0Rows.map Grid.ofRows
private theorem box18909_4_gram38_run0_eq : (box18909_4_gram37_left.bind (run row18909Orientation.signs 2 0x61947491)) = box18909_4_gram38_run0 := by decide +kernel

private theorem box18909_4_gram38_run : box18909_4_gram37_left.bind (run row18909Orientation.signs 2 0x61947491) = box18909_4_gram38_run0 :=
  box18909_4_gram38_run0_eq

private def box18909_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram38_run0 0 0 5 9 (24512128835271) false).map Grid.toRows)
private def box18909_4_gram38_left : Option (Grid 12) := box18909_4_gram38_leftRows.map Grid.ofRows
private theorem box18909_4_gram38_left_eq : splitChild? row18909Orientation.signs box18909_4_gram38_run0 0 0 5 9 (24512128835271) false = box18909_4_gram38_left := by decide +kernel

private def box18909_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram38_run0 0 0 5 9 (24512128835271) true).map Grid.toRows)
private def box18909_4_gram38_right : Option (Grid 12) := box18909_4_gram38_rightRows.map Grid.ofRows
private theorem box18909_4_gram38_right_eq : splitChild? row18909Orientation.signs box18909_4_gram38_run0 0 0 5 9 (24512128835271) true = box18909_4_gram38_right := by decide +kernel

private def box18909_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram38_left.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_4_gram39_run0 : Option (Grid 12) := box18909_4_gram39_run0Rows.map Grid.ofRows
private theorem box18909_4_gram39_run0_eq : (box18909_4_gram38_left.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_4_gram39_run0 := by decide +kernel

private theorem box18909_4_gram39_run : box18909_4_gram38_left.bind (run row18909Orientation.signs 2 0x54919051) = box18909_4_gram39_run0 :=
  box18909_4_gram39_run0_eq

private def box18909_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram39_run0 0 0 3 9 (-77475484013251) false).map Grid.toRows)
private def box18909_4_gram39_left : Option (Grid 12) := box18909_4_gram39_leftRows.map Grid.ofRows
private theorem box18909_4_gram39_left_eq : splitChild? row18909Orientation.signs box18909_4_gram39_run0 0 0 3 9 (-77475484013251) false = box18909_4_gram39_left := by decide +kernel

private def box18909_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram39_run0 0 0 3 9 (-77475484013251) true).map Grid.toRows)
private def box18909_4_gram39_right : Option (Grid 12) := box18909_4_gram39_rightRows.map Grid.ofRows
private theorem box18909_4_gram39_right_eq : splitChild? row18909Orientation.signs box18909_4_gram39_run0 0 0 3 9 (-77475484013251) true = box18909_4_gram39_right := by decide +kernel

private def box18909_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram39_left.bind (run row18909Orientation.signs 32 0x7296a195a97121303210a19572932153a971a195a971a19598538591a971a19576939853925372536052a9718541503163906397a17575937193814353914391))).map Grid.toRows)
private def box18909_4_gram40_run0 : Option (Grid 12) := box18909_4_gram40_run0Rows.map Grid.ofRows
private theorem box18909_4_gram40_run0_eq : (box18909_4_gram39_left.bind (run row18909Orientation.signs 32 0x7296a195a97121303210a19572932153a971a195a971a19598538591a971a19576939853925372536052a9718541503163906397a17575937193814353914391)) = box18909_4_gram40_run0 := by decide +kernel

private theorem box18909_4_gram40_run : box18909_4_gram39_left.bind (run row18909Orientation.signs 32 0x7296a195a97121303210a19572932153a971a195a971a19598538591a971a19576939853925372536052a9718541503163906397a17575937193814353914391) = box18909_4_gram40_run0 :=
  box18909_4_gram40_run0_eq

private def box18909_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram40_run0 0 0 1 9 (33586458817066) false).map Grid.toRows)
private def box18909_4_gram40_left : Option (Grid 12) := box18909_4_gram40_leftRows.map Grid.ofRows
private theorem box18909_4_gram40_left_eq : splitChild? row18909Orientation.signs box18909_4_gram40_run0 0 0 1 9 (33586458817066) false = box18909_4_gram40_left := by decide +kernel

private def box18909_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram40_run0 0 0 1 9 (33586458817066) true).map Grid.toRows)
private def box18909_4_gram40_right : Option (Grid 12) := box18909_4_gram40_rightRows.map Grid.ofRows
private theorem box18909_4_gram40_right_eq : splitChild? row18909Orientation.signs box18909_4_gram40_run0 0 0 1 9 (33586458817066) true = box18909_4_gram40_right := by decide +kernel

private def box18909_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram40_left.bind (run row18909Orientation.signs 32 0x864086baa6b8a8b6a69586956495859460939853645360526532a891a69165916391a9714051854150219840213032102196a195619471939263985381436372617276918591549153914391a9719051903161203210))).map Grid.toRows)
private def box18909_4_gram41_run0 : Option (Grid 12) := box18909_4_gram41_run0Rows.map Grid.ofRows
private theorem box18909_4_gram41_run0_eq : (box18909_4_gram40_left.bind (run row18909Orientation.signs 32 0x864086baa6b8a8b6a69586956495859460939853645360526532a891a69165916391a9714051854150219840213032102196a195619471939263985381436372617276918591549153914391a9719051903161203210)) = box18909_4_gram41_run0 := by decide +kernel

private def box18909_4_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram41_run0.bind (run row18909Orientation.signs 11 0x864086baa6b8a8b6a695869564958594609398536453))).map Grid.toRows)
private def box18909_4_gram41_run32 : Option (Grid 12) := box18909_4_gram41_run32Rows.map Grid.ofRows
private theorem box18909_4_gram41_run32_eq : (box18909_4_gram41_run0.bind (run row18909Orientation.signs 11 0x864086baa6b8a8b6a695869564958594609398536453)) = box18909_4_gram41_run32 := by decide +kernel

private theorem box18909_4_gram41_run : box18909_4_gram40_left.bind (run row18909Orientation.signs 43 0x864086baa6b8a8b6a69586956495859460939853645360526532a891a69165916391a9714051854150219840213032102196a195619471939263985381436372617276918591549153914391a9719051903161203210) = box18909_4_gram41_run32 :=
  run_from_eq row18909Orientation.signs 32 11 0x864086baa6b8a8b6a69586956495859460939853645360526532a891a69165916391a9714051854150219840213032102196a195619471939263985381436372617276918591549153914391a9719051903161203210 box18909_4_gram41_run0_eq (box18909_4_gram41_run32_eq)

def box18909_4_gram41 : Tree 12 := .close 43 0x864086baa6b8a8b6a69586956495859460939853645360526532a891a69165916391a9714051854150219840213032102196a195619471939263985381436372617276918591549153914391a9719051903161203210
private theorem box18909_4_gram41_checked : box18909_4_gram41.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram40_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram41_run (by decide +kernel)

private def box18909_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram40_right.bind (run row18909Orientation.signs 13 0x3120219661946493639263726172769143516120609254919031))).map Grid.toRows)
private def box18909_4_gram42_run0 : Option (Grid 12) := box18909_4_gram42_run0Rows.map Grid.ofRows
private theorem box18909_4_gram42_run0_eq : (box18909_4_gram40_right.bind (run row18909Orientation.signs 13 0x3120219661946493639263726172769143516120609254919031)) = box18909_4_gram42_run0 := by decide +kernel

private theorem box18909_4_gram42_run : box18909_4_gram40_right.bind (run row18909Orientation.signs 13 0x3120219661946493639263726172769143516120609254919031) = box18909_4_gram42_run0 :=
  box18909_4_gram42_run0_eq

def box18909_4_gram42 : Tree 12 := .close 13 0x3120219661946493639263726172769143516120609254919031
private theorem box18909_4_gram42_checked : box18909_4_gram42.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram40_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram42_run (by decide +kernel)

def box18909_4_gram40 : Tree 12 := .split 32 0x7296a195a97121303210a19572932153a971a195a971a19598538591a971a19576939853925372536052a9718541503163906397a17575937193814353914391 1 9 (33586458817066) box18909_4_gram41 box18909_4_gram42
private theorem box18909_4_gram40_checked : box18909_4_gram40.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram39_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram40_run box18909_4_gram40_left_eq box18909_4_gram40_right_eq box18909_4_gram41_checked box18909_4_gram42_checked

private def box18909_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram39_right.bind (run row18909Orientation.signs 6 0x769363906092925353919031))).map Grid.toRows)
private def box18909_4_gram43_run0 : Option (Grid 12) := box18909_4_gram43_run0Rows.map Grid.ofRows
private theorem box18909_4_gram43_run0_eq : (box18909_4_gram39_right.bind (run row18909Orientation.signs 6 0x769363906092925353919031)) = box18909_4_gram43_run0 := by decide +kernel

private theorem box18909_4_gram43_run : box18909_4_gram39_right.bind (run row18909Orientation.signs 6 0x769363906092925353919031) = box18909_4_gram43_run0 :=
  box18909_4_gram43_run0_eq

private def box18909_4_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram43_run0 0 0 1 9 (33586458817066) false).map Grid.toRows)
private def box18909_4_gram43_left : Option (Grid 12) := box18909_4_gram43_leftRows.map Grid.ofRows
private theorem box18909_4_gram43_left_eq : splitChild? row18909Orientation.signs box18909_4_gram43_run0 0 0 1 9 (33586458817066) false = box18909_4_gram43_left := by decide +kernel

private def box18909_4_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram43_run0 0 0 1 9 (33586458817066) true).map Grid.toRows)
private def box18909_4_gram43_right : Option (Grid 12) := box18909_4_gram43_rightRows.map Grid.ofRows
private theorem box18909_4_gram43_right_eq : splitChild? row18909Orientation.signs box18909_4_gram43_run0 0 0 1 9 (33586458817066) true = box18909_4_gram43_right := by decide +kernel

private def box18909_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram43_left.bind (run row18909Orientation.signs 32 0x6183814361328631432186508540213032105496429621966495639581949853645392536172605265327691659150218540213032102196639261727691854150312130612032107296619492532153814360925391439172919051))).map Grid.toRows)
private def box18909_4_gram44_run0 : Option (Grid 12) := box18909_4_gram44_run0Rows.map Grid.ofRows
private theorem box18909_4_gram44_run0_eq : (box18909_4_gram43_left.bind (run row18909Orientation.signs 32 0x6183814361328631432186508540213032105496429621966495639581949853645392536172605265327691659150218540213032102196639261727691854150312130612032107296619492532153814360925391439172919051)) = box18909_4_gram44_run0 := by decide +kernel

private def box18909_4_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram44_run0.bind (run row18909Orientation.signs 14 0x61838143613286314321865085402130321054964296219664956395))).map Grid.toRows)
private def box18909_4_gram44_run32 : Option (Grid 12) := box18909_4_gram44_run32Rows.map Grid.ofRows
private theorem box18909_4_gram44_run32_eq : (box18909_4_gram44_run0.bind (run row18909Orientation.signs 14 0x61838143613286314321865085402130321054964296219664956395)) = box18909_4_gram44_run32 := by decide +kernel

private theorem box18909_4_gram44_run : box18909_4_gram43_left.bind (run row18909Orientation.signs 46 0x6183814361328631432186508540213032105496429621966495639581949853645392536172605265327691659150218540213032102196639261727691854150312130612032107296619492532153814360925391439172919051) = box18909_4_gram44_run32 :=
  run_from_eq row18909Orientation.signs 32 14 0x6183814361328631432186508540213032105496429621966495639581949853645392536172605265327691659150218540213032102196639261727691854150312130612032107296619492532153814360925391439172919051 box18909_4_gram44_run0_eq (box18909_4_gram44_run32_eq)

def box18909_4_gram44 : Tree 12 := .close 46 0x6183814361328631432186508540213032105496429621966495639581949853645392536172605265327691659150218540213032102196639261727691854150312130612032107296619492532153814360925391439172919051
private theorem box18909_4_gram44_checked : box18909_4_gram44.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram43_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram44_run (by decide +kernel)

private def box18909_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram43_right.bind (run row18909Orientation.signs 20 0x91626152653265916391213032102196619465936493619363924391639043959253549153919031))).map Grid.toRows)
private def box18909_4_gram45_run0 : Option (Grid 12) := box18909_4_gram45_run0Rows.map Grid.ofRows
private theorem box18909_4_gram45_run0_eq : (box18909_4_gram43_right.bind (run row18909Orientation.signs 20 0x91626152653265916391213032102196619465936493619363924391639043959253549153919031)) = box18909_4_gram45_run0 := by decide +kernel

private theorem box18909_4_gram45_run : box18909_4_gram43_right.bind (run row18909Orientation.signs 20 0x91626152653265916391213032102196619465936493619363924391639043959253549153919031) = box18909_4_gram45_run0 :=
  box18909_4_gram45_run0_eq

def box18909_4_gram45 : Tree 12 := .close 20 0x91626152653265916391213032102196619465936493619363924391639043959253549153919031
private theorem box18909_4_gram45_checked : box18909_4_gram45.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram43_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram45_run (by decide +kernel)

def box18909_4_gram43 : Tree 12 := .split 6 0x769363906092925353919031 1 9 (33586458817066) box18909_4_gram44 box18909_4_gram45
private theorem box18909_4_gram43_checked : box18909_4_gram43.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram39_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram43_run box18909_4_gram43_left_eq box18909_4_gram43_right_eq box18909_4_gram44_checked box18909_4_gram45_checked

def box18909_4_gram39 : Tree 12 := .split 2 0x54919051 3 9 (-77475484013251) box18909_4_gram40 box18909_4_gram43
private theorem box18909_4_gram39_checked : box18909_4_gram39.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram38_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram39_run box18909_4_gram39_left_eq box18909_4_gram39_right_eq box18909_4_gram40_checked box18909_4_gram43_checked

private def box18909_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram38_right.bind (run row18909Orientation.signs 5 0xa1757253759154919051))).map Grid.toRows)
private def box18909_4_gram46_run0 : Option (Grid 12) := box18909_4_gram46_run0Rows.map Grid.ofRows
private theorem box18909_4_gram46_run0_eq : (box18909_4_gram38_right.bind (run row18909Orientation.signs 5 0xa1757253759154919051)) = box18909_4_gram46_run0 := by decide +kernel

private theorem box18909_4_gram46_run : box18909_4_gram38_right.bind (run row18909Orientation.signs 5 0xa1757253759154919051) = box18909_4_gram46_run0 :=
  box18909_4_gram46_run0_eq

private def box18909_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram46_run0 0 0 3 9 (-77475484013251) false).map Grid.toRows)
private def box18909_4_gram46_left : Option (Grid 12) := box18909_4_gram46_leftRows.map Grid.ofRows
private theorem box18909_4_gram46_left_eq : splitChild? row18909Orientation.signs box18909_4_gram46_run0 0 0 3 9 (-77475484013251) false = box18909_4_gram46_left := by decide +kernel

private def box18909_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram46_run0 0 0 3 9 (-77475484013251) true).map Grid.toRows)
private def box18909_4_gram46_right : Option (Grid 12) := box18909_4_gram46_rightRows.map Grid.ofRows
private theorem box18909_4_gram46_right_eq : splitChild? row18909Orientation.signs box18909_4_gram46_run0 0 0 3 9 (-77475484013251) true = box18909_4_gram46_right := by decide +kernel

private def box18909_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram46_left.bind (run row18909Orientation.signs 12 0xa195a971a195a971a195a971854163906397719381434391))).map Grid.toRows)
private def box18909_4_gram47_run0 : Option (Grid 12) := box18909_4_gram47_run0Rows.map Grid.ofRows
private theorem box18909_4_gram47_run0_eq : (box18909_4_gram46_left.bind (run row18909Orientation.signs 12 0xa195a971a195a971a195a971854163906397719381434391)) = box18909_4_gram47_run0 := by decide +kernel

private theorem box18909_4_gram47_run : box18909_4_gram46_left.bind (run row18909Orientation.signs 12 0xa195a971a195a971a195a971854163906397719381434391) = box18909_4_gram47_run0 :=
  box18909_4_gram47_run0_eq

private def box18909_4_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram47_run0 0 0 1 9 (33586458817066) false).map Grid.toRows)
private def box18909_4_gram47_left : Option (Grid 12) := box18909_4_gram47_leftRows.map Grid.ofRows
private theorem box18909_4_gram47_left_eq : splitChild? row18909Orientation.signs box18909_4_gram47_run0 0 0 1 9 (33586458817066) false = box18909_4_gram47_left := by decide +kernel

private def box18909_4_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram47_run0 0 0 1 9 (33586458817066) true).map Grid.toRows)
private def box18909_4_gram47_right : Option (Grid 12) := box18909_4_gram47_rightRows.map Grid.ofRows
private theorem box18909_4_gram47_right_eq : splitChild? row18909Orientation.signs box18909_4_gram47_run0 0 0 1 9 (33586458817066) true = box18909_4_gram47_right := by decide +kernel

private def box18909_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram47_left.bind (run row18909Orientation.signs 32 0x864086baa6b8a8b664958653645365326032a891a691a9714051854150315021321021966395a1956195859461947193985392538143615265328591549153914391a97192519831))).map Grid.toRows)
private def box18909_4_gram48_run0 : Option (Grid 12) := box18909_4_gram48_run0Rows.map Grid.ofRows
private theorem box18909_4_gram48_run0_eq : (box18909_4_gram47_left.bind (run row18909Orientation.signs 32 0x864086baa6b8a8b664958653645365326032a891a691a9714051854150315021321021966395a1956195859461947193985392538143615265328591549153914391a97192519831)) = box18909_4_gram48_run0 := by decide +kernel

private def box18909_4_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram48_run0.bind (run row18909Orientation.signs 4 0x864086baa6b8a8b6))).map Grid.toRows)
private def box18909_4_gram48_run32 : Option (Grid 12) := box18909_4_gram48_run32Rows.map Grid.ofRows
private theorem box18909_4_gram48_run32_eq : (box18909_4_gram48_run0.bind (run row18909Orientation.signs 4 0x864086baa6b8a8b6)) = box18909_4_gram48_run32 := by decide +kernel

private theorem box18909_4_gram48_run : box18909_4_gram47_left.bind (run row18909Orientation.signs 36 0x864086baa6b8a8b664958653645365326032a891a691a9714051854150315021321021966395a1956195859461947193985392538143615265328591549153914391a97192519831) = box18909_4_gram48_run32 :=
  run_from_eq row18909Orientation.signs 32 4 0x864086baa6b8a8b664958653645365326032a891a691a9714051854150315021321021966395a1956195859461947193985392538143615265328591549153914391a97192519831 box18909_4_gram48_run0_eq (box18909_4_gram48_run32_eq)

def box18909_4_gram48 : Tree 12 := .close 36 0x864086baa6b8a8b664958653645365326032a891a691a9714051854150315021321021966395a1956195859461947193985392538143615265328591549153914391a97192519831
private theorem box18909_4_gram48_checked : box18909_4_gram48.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram47_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram48_run (by decide +kernel)

private def box18909_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram47_right.bind (run row18909Orientation.signs 11 0x21966195619464539253615265326593639054919051))).map Grid.toRows)
private def box18909_4_gram49_run0 : Option (Grid 12) := box18909_4_gram49_run0Rows.map Grid.ofRows
private theorem box18909_4_gram49_run0_eq : (box18909_4_gram47_right.bind (run row18909Orientation.signs 11 0x21966195619464539253615265326593639054919051)) = box18909_4_gram49_run0 := by decide +kernel

private theorem box18909_4_gram49_run : box18909_4_gram47_right.bind (run row18909Orientation.signs 11 0x21966195619464539253615265326593639054919051) = box18909_4_gram49_run0 :=
  box18909_4_gram49_run0_eq

def box18909_4_gram49 : Tree 12 := .close 11 0x21966195619464539253615265326593639054919051
private theorem box18909_4_gram49_checked : box18909_4_gram49.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram47_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram49_run (by decide +kernel)

def box18909_4_gram47 : Tree 12 := .split 12 0xa195a971a195a971a195a971854163906397719381434391 1 9 (33586458817066) box18909_4_gram48 box18909_4_gram49
private theorem box18909_4_gram47_checked : box18909_4_gram47.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram46_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram47_run box18909_4_gram47_left_eq box18909_4_gram47_right_eq box18909_4_gram48_checked box18909_4_gram49_checked

private def box18909_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram46_right.bind (run row18909Orientation.signs 32 0x98539862853285418120829698538541983186318231865085408143617254326032769140516031432150218530213032105496729642962196639572939253647261726532769192312130321072964296219672939253647261727691923142312130321072964296219661957693649372939253639261526532438021303210659392532153405150315021639021303210215353919031))).map Grid.toRows)
private def box18909_4_gram50_run0 : Option (Grid 12) := box18909_4_gram50_run0Rows.map Grid.ofRows
private theorem box18909_4_gram50_run0_eq : (box18909_4_gram46_right.bind (run row18909Orientation.signs 32 0x98539862853285418120829698538541983186318231865085408143617254326032769140516031432150218530213032105496729642962196639572939253647261726532769192312130321072964296219672939253647261727691923142312130321072964296219661957693649372939253639261526532438021303210659392532153405150315021639021303210215353919031)) = box18909_4_gram50_run0 := by decide +kernel

private def box18909_4_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram50_run0.bind (run row18909Orientation.signs 32 0x985398628532854181208296985385419831863182318650854081436172543260327691405160314321502185302130321054967296429621966395729392536472617265327691923121303210729642962196729392536472))).map Grid.toRows)
private def box18909_4_gram50_run32 : Option (Grid 12) := box18909_4_gram50_run32Rows.map Grid.ofRows
private theorem box18909_4_gram50_run32_eq : (box18909_4_gram50_run0.bind (run row18909Orientation.signs 32 0x985398628532854181208296985385419831863182318650854081436172543260327691405160314321502185302130321054967296429621966395729392536472617265327691923121303210729642962196729392536472)) = box18909_4_gram50_run32 := by decide +kernel

private def box18909_4_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram50_run32.bind (run row18909Orientation.signs 13 0x9853986285328541812082969853854198318631823186508540))).map Grid.toRows)
private def box18909_4_gram50_run64 : Option (Grid 12) := box18909_4_gram50_run64Rows.map Grid.ofRows
private theorem box18909_4_gram50_run64_eq : (box18909_4_gram50_run32.bind (run row18909Orientation.signs 13 0x9853986285328541812082969853854198318631823186508540)) = box18909_4_gram50_run64 := by decide +kernel

private theorem box18909_4_gram50_run : box18909_4_gram46_right.bind (run row18909Orientation.signs 77 0x98539862853285418120829698538541983186318231865085408143617254326032769140516031432150218530213032105496729642962196639572939253647261726532769192312130321072964296219672939253647261727691923142312130321072964296219661957693649372939253639261526532438021303210659392532153405150315021639021303210215353919031) = box18909_4_gram50_run64 :=
  run_from_eq row18909Orientation.signs 32 45 0x98539862853285418120829698538541983186318231865085408143617254326032769140516031432150218530213032105496729642962196639572939253647261726532769192312130321072964296219672939253647261727691923142312130321072964296219661957693649372939253639261526532438021303210659392532153405150315021639021303210215353919031 box18909_4_gram50_run0_eq (run_from_eq row18909Orientation.signs 32 13 0x985398628532854181208296985385419831863182318650854081436172543260327691405160314321502185302130321054967296429621966395729392536472617265327691923121303210729642962196729392536472 box18909_4_gram50_run32_eq (box18909_4_gram50_run64_eq))

def box18909_4_gram50 : Tree 12 := .close 77 0x98539862853285418120829698538541983186318231865085408143617254326032769140516031432150218530213032105496729642962196639572939253647261726532769192312130321072964296219672939253647261727691923142312130321072964296219661957693649372939253639261526532438021303210659392532153405150315021639021303210215353919031
private theorem box18909_4_gram50_checked : box18909_4_gram50.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram46_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram50_run (by decide +kernel)

def box18909_4_gram46 : Tree 12 := .split 5 0xa1757253759154919051 3 9 (-77475484013251) box18909_4_gram47 box18909_4_gram50
private theorem box18909_4_gram46_checked : box18909_4_gram46.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram38_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram46_run box18909_4_gram46_left_eq box18909_4_gram46_right_eq box18909_4_gram47_checked box18909_4_gram50_checked

def box18909_4_gram38 : Tree 12 := .split 2 0x61947491 5 9 (24512128835271) box18909_4_gram39 box18909_4_gram46
private theorem box18909_4_gram38_checked : box18909_4_gram38.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram37_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram38_run box18909_4_gram38_left_eq box18909_4_gram38_right_eq box18909_4_gram39_checked box18909_4_gram46_checked

private theorem box18909_4_gram51_run : box18909_4_gram37_right.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram37_right :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram37_right

private def box18909_4_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram37_right 0 0 5 9 (24512128835271) false).map Grid.toRows)
private def box18909_4_gram51_left : Option (Grid 12) := box18909_4_gram51_leftRows.map Grid.ofRows
private theorem box18909_4_gram51_left_eq : splitChild? row18909Orientation.signs box18909_4_gram37_right 0 0 5 9 (24512128835271) false = box18909_4_gram51_left := by decide +kernel

private def box18909_4_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram37_right 0 0 5 9 (24512128835271) true).map Grid.toRows)
private def box18909_4_gram51_right : Option (Grid 12) := box18909_4_gram51_rightRows.map Grid.ofRows
private theorem box18909_4_gram51_right_eq : splitChild? row18909Orientation.signs box18909_4_gram37_right 0 0 5 9 (24512128835271) true = box18909_4_gram51_right := by decide +kernel

private def box18909_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram51_left.bind (run row18909Orientation.signs 8 0x21536092435190515031925354915391))).map Grid.toRows)
private def box18909_4_gram52_run0 : Option (Grid 12) := box18909_4_gram52_run0Rows.map Grid.ofRows
private theorem box18909_4_gram52_run0_eq : (box18909_4_gram51_left.bind (run row18909Orientation.signs 8 0x21536092435190515031925354915391)) = box18909_4_gram52_run0 := by decide +kernel

private theorem box18909_4_gram52_run : box18909_4_gram51_left.bind (run row18909Orientation.signs 8 0x21536092435190515031925354915391) = box18909_4_gram52_run0 :=
  box18909_4_gram52_run0_eq

private def box18909_4_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram52_run0 0 0 3 9 (-77475484013251) false).map Grid.toRows)
private def box18909_4_gram52_left : Option (Grid 12) := box18909_4_gram52_leftRows.map Grid.ofRows
private theorem box18909_4_gram52_left_eq : splitChild? row18909Orientation.signs box18909_4_gram52_run0 0 0 3 9 (-77475484013251) false = box18909_4_gram52_left := by decide +kernel

private def box18909_4_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram52_run0 0 0 3 9 (-77475484013251) true).map Grid.toRows)
private def box18909_4_gram52_right : Option (Grid 12) := box18909_4_gram52_rightRows.map Grid.ofRows
private theorem box18909_4_gram52_right_eq : splitChild? row18909Orientation.signs box18909_4_gram52_run0 0 0 3 9 (-77475484013251) true = box18909_4_gram52_right := by decide +kernel

private def box18909_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram52_left.bind (run row18909Orientation.signs 15 0x653263913210659461946493215363925431639032104395903121303210))).map Grid.toRows)
private def box18909_4_gram53_run0 : Option (Grid 12) := box18909_4_gram53_run0Rows.map Grid.ofRows
private theorem box18909_4_gram53_run0_eq : (box18909_4_gram52_left.bind (run row18909Orientation.signs 15 0x653263913210659461946493215363925431639032104395903121303210)) = box18909_4_gram53_run0 := by decide +kernel

private theorem box18909_4_gram53_run : box18909_4_gram52_left.bind (run row18909Orientation.signs 15 0x653263913210659461946493215363925431639032104395903121303210) = box18909_4_gram53_run0 :=
  box18909_4_gram53_run0_eq

def box18909_4_gram53 : Tree 12 := .close 15 0x653263913210659461946493215363925431639032104395903121303210
private theorem box18909_4_gram53_checked : box18909_4_gram53.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram52_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram53_run (by decide +kernel)

private def box18909_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram52_right.bind (run row18909Orientation.signs 15 0x106363526152605265326591639161946593649361936392439163903210))).map Grid.toRows)
private def box18909_4_gram54_run0 : Option (Grid 12) := box18909_4_gram54_run0Rows.map Grid.ofRows
private theorem box18909_4_gram54_run0_eq : (box18909_4_gram52_right.bind (run row18909Orientation.signs 15 0x106363526152605265326591639161946593649361936392439163903210)) = box18909_4_gram54_run0 := by decide +kernel

private theorem box18909_4_gram54_run : box18909_4_gram52_right.bind (run row18909Orientation.signs 15 0x106363526152605265326591639161946593649361936392439163903210) = box18909_4_gram54_run0 :=
  box18909_4_gram54_run0_eq

def box18909_4_gram54 : Tree 12 := .close 15 0x106363526152605265326591639161946593649361936392439163903210
private theorem box18909_4_gram54_checked : box18909_4_gram54.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram52_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram54_run (by decide +kernel)

def box18909_4_gram52 : Tree 12 := .split 8 0x21536092435190515031925354915391 3 9 (-77475484013251) box18909_4_gram53 box18909_4_gram54
private theorem box18909_4_gram52_checked : box18909_4_gram52.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram51_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram52_run box18909_4_gram52_left_eq box18909_4_gram52_right_eq box18909_4_gram53_checked box18909_4_gram54_checked

private def box18909_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram51_right.bind (run row18909Orientation.signs 3 0x435154919051))).map Grid.toRows)
private def box18909_4_gram55_run0 : Option (Grid 12) := box18909_4_gram55_run0Rows.map Grid.ofRows
private theorem box18909_4_gram55_run0_eq : (box18909_4_gram51_right.bind (run row18909Orientation.signs 3 0x435154919051)) = box18909_4_gram55_run0 := by decide +kernel

private theorem box18909_4_gram55_run : box18909_4_gram51_right.bind (run row18909Orientation.signs 3 0x435154919051) = box18909_4_gram55_run0 :=
  box18909_4_gram55_run0_eq

private def box18909_4_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram55_run0 0 0 3 9 (-77475484013251) false).map Grid.toRows)
private def box18909_4_gram55_left : Option (Grid 12) := box18909_4_gram55_leftRows.map Grid.ofRows
private theorem box18909_4_gram55_left_eq : splitChild? row18909Orientation.signs box18909_4_gram55_run0 0 0 3 9 (-77475484013251) false = box18909_4_gram55_left := by decide +kernel

private def box18909_4_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram55_run0 0 0 3 9 (-77475484013251) true).map Grid.toRows)
private def box18909_4_gram55_right : Option (Grid 12) := box18909_4_gram55_rightRows.map Grid.ofRows
private theorem box18909_4_gram55_right_eq : splitChild? row18909Orientation.signs box18909_4_gram55_run0 0 0 3 9 (-77475484013251) true = box18909_4_gram55_right := by decide +kernel

private def box18909_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram55_left.bind (run row18909Orientation.signs 17 0x21966195916565946194645392536152653254313210639765932153539143916390))).map Grid.toRows)
private def box18909_4_gram56_run0 : Option (Grid 12) := box18909_4_gram56_run0Rows.map Grid.ofRows
private theorem box18909_4_gram56_run0_eq : (box18909_4_gram55_left.bind (run row18909Orientation.signs 17 0x21966195916565946194645392536152653254313210639765932153539143916390)) = box18909_4_gram56_run0 := by decide +kernel

private theorem box18909_4_gram56_run : box18909_4_gram55_left.bind (run row18909Orientation.signs 17 0x21966195916565946194645392536152653254313210639765932153539143916390) = box18909_4_gram56_run0 :=
  box18909_4_gram56_run0_eq

def box18909_4_gram56 : Tree 12 := .close 17 0x21966195916565946194645392536152653254313210639765932153539143916390
private theorem box18909_4_gram56_checked : box18909_4_gram56.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram55_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram56_run (by decide +kernel)

private def box18909_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram55_right.bind (run row18909Orientation.signs 2 0x60929253))).map Grid.toRows)
private def box18909_4_gram57_run0 : Option (Grid 12) := box18909_4_gram57_run0Rows.map Grid.ofRows
private theorem box18909_4_gram57_run0_eq : (box18909_4_gram55_right.bind (run row18909Orientation.signs 2 0x60929253)) = box18909_4_gram57_run0 := by decide +kernel

private theorem box18909_4_gram57_run : box18909_4_gram55_right.bind (run row18909Orientation.signs 2 0x60929253) = box18909_4_gram57_run0 :=
  box18909_4_gram57_run0_eq

private def box18909_4_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram57_run0 0 0 1 9 (64949496595379) false).map Grid.toRows)
private def box18909_4_gram57_left : Option (Grid 12) := box18909_4_gram57_leftRows.map Grid.ofRows
private theorem box18909_4_gram57_left_eq : splitChild? row18909Orientation.signs box18909_4_gram57_run0 0 0 1 9 (64949496595379) false = box18909_4_gram57_left := by decide +kernel

private def box18909_4_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram57_run0 0 0 1 9 (64949496595379) true).map Grid.toRows)
private def box18909_4_gram57_right : Option (Grid 12) := box18909_4_gram57_rightRows.map Grid.ofRows
private theorem box18909_4_gram57_right_eq : splitChild? row18909Orientation.signs box18909_4_gram57_run0 0 0 1 9 (64949496595379) true = box18909_4_gram57_right := by decide +kernel

private def box18909_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram57_left.bind (run row18909Orientation.signs 15 0x615265326591639132102196619464936193639263909253539143919051))).map Grid.toRows)
private def box18909_4_gram58_run0 : Option (Grid 12) := box18909_4_gram58_run0Rows.map Grid.ofRows
private theorem box18909_4_gram58_run0_eq : (box18909_4_gram57_left.bind (run row18909Orientation.signs 15 0x615265326591639132102196619464936193639263909253539143919051)) = box18909_4_gram58_run0 := by decide +kernel

private theorem box18909_4_gram58_run : box18909_4_gram57_left.bind (run row18909Orientation.signs 15 0x615265326591639132102196619464936193639263909253539143919051) = box18909_4_gram58_run0 :=
  box18909_4_gram58_run0_eq

def box18909_4_gram58 : Tree 12 := .close 15 0x615265326591639132102196619464936193639263909253539143919051
private theorem box18909_4_gram58_checked : box18909_4_gram58.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram57_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram58_run (by decide +kernel)

private def box18909_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram57_right.bind (run row18909Orientation.signs 18 0x659464536392653263916390321061946593649392532153609254915391439190316390))).map Grid.toRows)
private def box18909_4_gram59_run0 : Option (Grid 12) := box18909_4_gram59_run0Rows.map Grid.ofRows
private theorem box18909_4_gram59_run0_eq : (box18909_4_gram57_right.bind (run row18909Orientation.signs 18 0x659464536392653263916390321061946593649392532153609254915391439190316390)) = box18909_4_gram59_run0 := by decide +kernel

private theorem box18909_4_gram59_run : box18909_4_gram57_right.bind (run row18909Orientation.signs 18 0x659464536392653263916390321061946593649392532153609254915391439190316390) = box18909_4_gram59_run0 :=
  box18909_4_gram59_run0_eq

def box18909_4_gram59 : Tree 12 := .close 18 0x659464536392653263916390321061946593649392532153609254915391439190316390
private theorem box18909_4_gram59_checked : box18909_4_gram59.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram57_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram59_run (by decide +kernel)

def box18909_4_gram57 : Tree 12 := .split 2 0x60929253 1 9 (64949496595379) box18909_4_gram58 box18909_4_gram59
private theorem box18909_4_gram57_checked : box18909_4_gram57.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram55_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram57_run box18909_4_gram57_left_eq box18909_4_gram57_right_eq box18909_4_gram58_checked box18909_4_gram59_checked

def box18909_4_gram55 : Tree 12 := .split 3 0x435154919051 3 9 (-77475484013251) box18909_4_gram56 box18909_4_gram57
private theorem box18909_4_gram55_checked : box18909_4_gram55.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram51_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram55_run box18909_4_gram55_left_eq box18909_4_gram55_right_eq box18909_4_gram56_checked box18909_4_gram57_checked

def box18909_4_gram51 : Tree 12 := .split 0 0x0 5 9 (24512128835271) box18909_4_gram52 box18909_4_gram55
private theorem box18909_4_gram51_checked : box18909_4_gram51.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram37_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram51_run box18909_4_gram51_left_eq box18909_4_gram51_right_eq box18909_4_gram52_checked box18909_4_gram55_checked

def box18909_4_gram37 : Tree 12 := .split 1 0x6397 1 9 (49267977706223) box18909_4_gram38 box18909_4_gram51
private theorem box18909_4_gram37_checked : box18909_4_gram37.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram36_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram37_run box18909_4_gram37_left_eq box18909_4_gram37_right_eq box18909_4_gram38_checked box18909_4_gram51_checked

private theorem box18909_4_gram60_run : box18909_4_gram36_right.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram36_right :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram36_right

private def box18909_4_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram36_right 0 0 1 9 (49267977706223) false).map Grid.toRows)
private def box18909_4_gram60_left : Option (Grid 12) := box18909_4_gram60_leftRows.map Grid.ofRows
private theorem box18909_4_gram60_left_eq : splitChild? row18909Orientation.signs box18909_4_gram36_right 0 0 1 9 (49267977706223) false = box18909_4_gram60_left := by decide +kernel

private def box18909_4_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram36_right 0 0 1 9 (49267977706223) true).map Grid.toRows)
private def box18909_4_gram60_right : Option (Grid 12) := box18909_4_gram60_rightRows.map Grid.ofRows
private theorem box18909_4_gram60_right_eq : splitChild? row18909Orientation.signs box18909_4_gram36_right 0 0 1 9 (49267977706223) true = box18909_4_gram60_right := by decide +kernel

private def box18909_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram60_left.bind (run row18909Orientation.signs 23 0x21536172769172937653639272919231639021306120321021536092905192315031213032106194215353919031))).map Grid.toRows)
private def box18909_4_gram61_run0 : Option (Grid 12) := box18909_4_gram61_run0Rows.map Grid.ofRows
private theorem box18909_4_gram61_run0_eq : (box18909_4_gram60_left.bind (run row18909Orientation.signs 23 0x21536172769172937653639272919231639021306120321021536092905192315031213032106194215353919031)) = box18909_4_gram61_run0 := by decide +kernel

private theorem box18909_4_gram61_run : box18909_4_gram60_left.bind (run row18909Orientation.signs 23 0x21536172769172937653639272919231639021306120321021536092905192315031213032106194215353919031) = box18909_4_gram61_run0 :=
  box18909_4_gram61_run0_eq

private def box18909_4_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram61_run0 0 0 5 9 (24512128835271) false).map Grid.toRows)
private def box18909_4_gram61_left : Option (Grid 12) := box18909_4_gram61_leftRows.map Grid.ofRows
private theorem box18909_4_gram61_left_eq : splitChild? row18909Orientation.signs box18909_4_gram61_run0 0 0 5 9 (24512128835271) false = box18909_4_gram61_left := by decide +kernel

private def box18909_4_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram61_run0 0 0 5 9 (24512128835271) true).map Grid.toRows)
private def box18909_4_gram61_right : Option (Grid 12) := box18909_4_gram61_rightRows.map Grid.ofRows
private theorem box18909_4_gram61_right_eq : splitChild? row18909Orientation.signs box18909_4_gram61_run0 0 0 5 9 (24512128835271) true = box18909_4_gram61_right := by decide +kernel

private def box18909_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram61_left.bind (run row18909Orientation.signs 8 0x61726491729692536172769121303210))).map Grid.toRows)
private def box18909_4_gram62_run0 : Option (Grid 12) := box18909_4_gram62_run0Rows.map Grid.ofRows
private theorem box18909_4_gram62_run0_eq : (box18909_4_gram61_left.bind (run row18909Orientation.signs 8 0x61726491729692536172769121303210)) = box18909_4_gram62_run0 := by decide +kernel

private theorem box18909_4_gram62_run : box18909_4_gram61_left.bind (run row18909Orientation.signs 8 0x61726491729692536172769121303210) = box18909_4_gram62_run0 :=
  box18909_4_gram62_run0_eq

private def box18909_4_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram62_run0 0 0 3 9 (-37761787956357) false).map Grid.toRows)
private def box18909_4_gram62_left : Option (Grid 12) := box18909_4_gram62_leftRows.map Grid.ofRows
private theorem box18909_4_gram62_left_eq : splitChild? row18909Orientation.signs box18909_4_gram62_run0 0 0 3 9 (-37761787956357) false = box18909_4_gram62_left := by decide +kernel

private def box18909_4_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram62_run0 0 0 3 9 (-37761787956357) true).map Grid.toRows)
private def box18909_4_gram62_right : Option (Grid 12) := box18909_4_gram62_rightRows.map Grid.ofRows
private theorem box18909_4_gram62_right_eq : splitChild? row18909Orientation.signs box18909_4_gram62_run0 0 0 3 9 (-37761787956357) true = box18909_4_gram62_right := by decide +kernel

private theorem box18909_4_gram63_run : box18909_4_gram62_left.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram62_left :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram62_left

private def box18909_4_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram62_left 0 0 1 9 (33586458817066) false).map Grid.toRows)
private def box18909_4_gram63_left : Option (Grid 12) := box18909_4_gram63_leftRows.map Grid.ofRows
private theorem box18909_4_gram63_left_eq : splitChild? row18909Orientation.signs box18909_4_gram62_left 0 0 1 9 (33586458817066) false = box18909_4_gram63_left := by decide +kernel

private def box18909_4_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram62_left 0 0 1 9 (33586458817066) true).map Grid.toRows)
private def box18909_4_gram63_right : Option (Grid 12) := box18909_4_gram63_rightRows.map Grid.ofRows
private theorem box18909_4_gram63_right_eq : splitChild? row18909Orientation.signs box18909_4_gram62_left 0 0 1 9 (33586458817066) true = box18909_4_gram63_right := by decide +kernel

private def box18909_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram63_left.bind (run row18909Orientation.signs 32 0x61838143617263917291435186314321865085408140213032107296429621966495925361726032769165916491639172914051923150315021853021303210729661942153617254915391439172919231))).map Grid.toRows)
private def box18909_4_gram64_run0 : Option (Grid 12) := box18909_4_gram64_run0Rows.map Grid.ofRows
private theorem box18909_4_gram64_run0_eq : (box18909_4_gram63_left.bind (run row18909Orientation.signs 32 0x61838143617263917291435186314321865085408140213032107296429621966495925361726032769165916491639172914051923150315021853021303210729661942153617254915391439172919231)) = box18909_4_gram64_run0 := by decide +kernel

private def box18909_4_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram64_run0.bind (run row18909Orientation.signs 9 0x618381436172639172914351863143218650))).map Grid.toRows)
private def box18909_4_gram64_run32 : Option (Grid 12) := box18909_4_gram64_run32Rows.map Grid.ofRows
private theorem box18909_4_gram64_run32_eq : (box18909_4_gram64_run0.bind (run row18909Orientation.signs 9 0x618381436172639172914351863143218650)) = box18909_4_gram64_run32 := by decide +kernel

private theorem box18909_4_gram64_run : box18909_4_gram63_left.bind (run row18909Orientation.signs 41 0x61838143617263917291435186314321865085408140213032107296429621966495925361726032769165916491639172914051923150315021853021303210729661942153617254915391439172919231) = box18909_4_gram64_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x61838143617263917291435186314321865085408140213032107296429621966495925361726032769165916491639172914051923150315021853021303210729661942153617254915391439172919231 box18909_4_gram64_run0_eq (box18909_4_gram64_run32_eq)

def box18909_4_gram64 : Tree 12 := .close 41 0x61838143617263917291435186314321865085408140213032107296429621966495925361726032769165916491639172914051923150315021853021303210729661942153617254915391439172919231
private theorem box18909_4_gram64_checked : box18909_4_gram64.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram63_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram64_run (by decide +kernel)

private def box18909_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram63_right.bind (run row18909Orientation.signs 2 0x21966194))).map Grid.toRows)
private def box18909_4_gram65_run0 : Option (Grid 12) := box18909_4_gram65_run0Rows.map Grid.ofRows
private theorem box18909_4_gram65_run0_eq : (box18909_4_gram63_right.bind (run row18909Orientation.signs 2 0x21966194)) = box18909_4_gram65_run0 := by decide +kernel

private theorem box18909_4_gram65_run : box18909_4_gram63_right.bind (run row18909Orientation.signs 2 0x21966194) = box18909_4_gram65_run0 :=
  box18909_4_gram65_run0_eq

def box18909_4_gram65 : Tree 12 := .close 2 0x21966194
private theorem box18909_4_gram65_checked : box18909_4_gram65.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram63_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram65_run (by decide +kernel)

def box18909_4_gram63 : Tree 12 := .split 0 0x0 1 9 (33586458817066) box18909_4_gram64 box18909_4_gram65
private theorem box18909_4_gram63_checked : box18909_4_gram63.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram62_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram63_run box18909_4_gram63_left_eq box18909_4_gram63_right_eq box18909_4_gram64_checked box18909_4_gram65_checked

private def box18909_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram62_right.bind (run row18909Orientation.signs 3 0x219661949173))).map Grid.toRows)
private def box18909_4_gram66_run0 : Option (Grid 12) := box18909_4_gram66_run0Rows.map Grid.ofRows
private theorem box18909_4_gram66_run0_eq : (box18909_4_gram62_right.bind (run row18909Orientation.signs 3 0x219661949173)) = box18909_4_gram66_run0 := by decide +kernel

private theorem box18909_4_gram66_run : box18909_4_gram62_right.bind (run row18909Orientation.signs 3 0x219661949173) = box18909_4_gram66_run0 :=
  box18909_4_gram66_run0_eq

def box18909_4_gram66 : Tree 12 := .close 3 0x219661949173
private theorem box18909_4_gram66_checked : box18909_4_gram66.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram62_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram66_run (by decide +kernel)

def box18909_4_gram62 : Tree 12 := .split 8 0x61726491729692536172769121303210 3 9 (-37761787956357) box18909_4_gram63 box18909_4_gram66
private theorem box18909_4_gram62_checked : box18909_4_gram62.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram61_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram62_run box18909_4_gram62_left_eq box18909_4_gram62_right_eq box18909_4_gram63_checked box18909_4_gram66_checked

private def box18909_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram61_right.bind (run row18909Orientation.signs 23 0x31202196619492536172913276916491729192319321213032107296925321536172769153917291925121303210))).map Grid.toRows)
private def box18909_4_gram67_run0 : Option (Grid 12) := box18909_4_gram67_run0Rows.map Grid.ofRows
private theorem box18909_4_gram67_run0_eq : (box18909_4_gram61_right.bind (run row18909Orientation.signs 23 0x31202196619492536172913276916491729192319321213032107296925321536172769153917291925121303210)) = box18909_4_gram67_run0 := by decide +kernel

private theorem box18909_4_gram67_run : box18909_4_gram61_right.bind (run row18909Orientation.signs 23 0x31202196619492536172913276916491729192319321213032107296925321536172769153917291925121303210) = box18909_4_gram67_run0 :=
  box18909_4_gram67_run0_eq

def box18909_4_gram67 : Tree 12 := .close 23 0x31202196619492536172913276916491729192319321213032107296925321536172769153917291925121303210
private theorem box18909_4_gram67_checked : box18909_4_gram67.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram61_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram67_run (by decide +kernel)

def box18909_4_gram61 : Tree 12 := .split 23 0x21536172769172937653639272919231639021306120321021536092905192315031213032106194215353919031 5 9 (24512128835271) box18909_4_gram62 box18909_4_gram67
private theorem box18909_4_gram61_checked : box18909_4_gram61.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram60_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram61_run box18909_4_gram61_left_eq box18909_4_gram61_right_eq box18909_4_gram62_checked box18909_4_gram67_checked

private def box18909_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram60_right.bind (run row18909Orientation.signs 4 0x4391439554919031))).map Grid.toRows)
private def box18909_4_gram68_run0 : Option (Grid 12) := box18909_4_gram68_run0Rows.map Grid.ofRows
private theorem box18909_4_gram68_run0_eq : (box18909_4_gram60_right.bind (run row18909Orientation.signs 4 0x4391439554919031)) = box18909_4_gram68_run0 := by decide +kernel

private theorem box18909_4_gram68_run : box18909_4_gram60_right.bind (run row18909Orientation.signs 4 0x4391439554919031) = box18909_4_gram68_run0 :=
  box18909_4_gram68_run0_eq

private def box18909_4_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram68_run0 0 0 5 9 (24512128835271) false).map Grid.toRows)
private def box18909_4_gram68_left : Option (Grid 12) := box18909_4_gram68_leftRows.map Grid.ofRows
private theorem box18909_4_gram68_left_eq : splitChild? row18909Orientation.signs box18909_4_gram68_run0 0 0 5 9 (24512128835271) false = box18909_4_gram68_left := by decide +kernel

private def box18909_4_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram68_run0 0 0 5 9 (24512128835271) true).map Grid.toRows)
private def box18909_4_gram68_right : Option (Grid 12) := box18909_4_gram68_rightRows.map Grid.ofRows
private theorem box18909_4_gram68_right_eq : splitChild? row18909Orientation.signs box18909_4_gram68_run0 0 0 5 9 (24512128835271) true = box18909_4_gram68_right := by decide +kernel

private def box18909_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram68_left.bind (run row18909Orientation.signs 32 0x6532659163913271726176316321213032107296219661946493619363526591213061203210219661946593649361936352605265916120605265946194649363925021639021303210925321536092213032109253215354915391))).map Grid.toRows)
private def box18909_4_gram69_run0 : Option (Grid 12) := box18909_4_gram69_run0Rows.map Grid.ofRows
private theorem box18909_4_gram69_run0_eq : (box18909_4_gram68_left.bind (run row18909Orientation.signs 32 0x6532659163913271726176316321213032107296219661946493619363526591213061203210219661946593649361936352605265916120605265946194649363925021639021303210925321536092213032109253215354915391)) = box18909_4_gram69_run0 := by decide +kernel

private def box18909_4_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram69_run0.bind (run row18909Orientation.signs 14 0x65326591639132717261763163212130321072962196619464936193))).map Grid.toRows)
private def box18909_4_gram69_run32 : Option (Grid 12) := box18909_4_gram69_run32Rows.map Grid.ofRows
private theorem box18909_4_gram69_run32_eq : (box18909_4_gram69_run0.bind (run row18909Orientation.signs 14 0x65326591639132717261763163212130321072962196619464936193)) = box18909_4_gram69_run32 := by decide +kernel

private theorem box18909_4_gram69_run : box18909_4_gram68_left.bind (run row18909Orientation.signs 46 0x6532659163913271726176316321213032107296219661946493619363526591213061203210219661946593649361936352605265916120605265946194649363925021639021303210925321536092213032109253215354915391) = box18909_4_gram69_run32 :=
  run_from_eq row18909Orientation.signs 32 14 0x6532659163913271726176316321213032107296219661946493619363526591213061203210219661946593649361936352605265916120605265946194649363925021639021303210925321536092213032109253215354915391 box18909_4_gram69_run0_eq (box18909_4_gram69_run32_eq)

def box18909_4_gram69 : Tree 12 := .close 46 0x6532659163913271726176316321213032107296219661946493619363526591213061203210219661946593649361936352605265916120605265946194649363925021639021303210925321536092213032109253215354915391
private theorem box18909_4_gram69_checked : box18909_4_gram69.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram68_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram69_run (by decide +kernel)

private def box18909_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram68_right.bind (run row18909Orientation.signs 3 0x609292539051))).map Grid.toRows)
private def box18909_4_gram70_run0 : Option (Grid 12) := box18909_4_gram70_run0Rows.map Grid.ofRows
private theorem box18909_4_gram70_run0_eq : (box18909_4_gram68_right.bind (run row18909Orientation.signs 3 0x609292539051)) = box18909_4_gram70_run0 := by decide +kernel

private theorem box18909_4_gram70_run : box18909_4_gram68_right.bind (run row18909Orientation.signs 3 0x609292539051) = box18909_4_gram70_run0 :=
  box18909_4_gram70_run0_eq

private def box18909_4_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram70_run0 0 0 3 9 (-37761787956357) false).map Grid.toRows)
private def box18909_4_gram70_left : Option (Grid 12) := box18909_4_gram70_leftRows.map Grid.ofRows
private theorem box18909_4_gram70_left_eq : splitChild? row18909Orientation.signs box18909_4_gram70_run0 0 0 3 9 (-37761787956357) false = box18909_4_gram70_left := by decide +kernel

private def box18909_4_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram70_run0 0 0 3 9 (-37761787956357) true).map Grid.toRows)
private def box18909_4_gram70_right : Option (Grid 12) := box18909_4_gram70_rightRows.map Grid.ofRows
private theorem box18909_4_gram70_right_eq : splitChild? row18909Orientation.signs box18909_4_gram70_run0 0 0 3 9 (-37761787956357) true = box18909_4_gram70_right := by decide +kernel

private def box18909_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram70_left.bind (run row18909Orientation.signs 6 0x619465936493639292536390))).map Grid.toRows)
private def box18909_4_gram71_run0 : Option (Grid 12) := box18909_4_gram71_run0Rows.map Grid.ofRows
private theorem box18909_4_gram71_run0_eq : (box18909_4_gram70_left.bind (run row18909Orientation.signs 6 0x619465936493639292536390)) = box18909_4_gram71_run0 := by decide +kernel

private theorem box18909_4_gram71_run : box18909_4_gram70_left.bind (run row18909Orientation.signs 6 0x619465936493639292536390) = box18909_4_gram71_run0 :=
  box18909_4_gram71_run0_eq

private def box18909_4_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram71_run0 0 0 1 9 (64949496595379) false).map Grid.toRows)
private def box18909_4_gram71_left : Option (Grid 12) := box18909_4_gram71_leftRows.map Grid.ofRows
private theorem box18909_4_gram71_left_eq : splitChild? row18909Orientation.signs box18909_4_gram71_run0 0 0 1 9 (64949496595379) false = box18909_4_gram71_left := by decide +kernel

private def box18909_4_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram71_run0 0 0 1 9 (64949496595379) true).map Grid.toRows)
private def box18909_4_gram71_right : Option (Grid 12) := box18909_4_gram71_rightRows.map Grid.ofRows
private theorem box18909_4_gram71_right_eq : splitChild? row18909Orientation.signs box18909_4_gram71_run0 0 0 1 9 (64949496595379) true = box18909_4_gram71_right := by decide +kernel

private def box18909_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram71_left.bind (run row18909Orientation.signs 11 0x21966195659461946453615265325491639153914391))).map Grid.toRows)
private def box18909_4_gram72_run0 : Option (Grid 12) := box18909_4_gram72_run0Rows.map Grid.ofRows
private theorem box18909_4_gram72_run0_eq : (box18909_4_gram71_left.bind (run row18909Orientation.signs 11 0x21966195659461946453615265325491639153914391)) = box18909_4_gram72_run0 := by decide +kernel

private theorem box18909_4_gram72_run : box18909_4_gram71_left.bind (run row18909Orientation.signs 11 0x21966195659461946453615265325491639153914391) = box18909_4_gram72_run0 :=
  box18909_4_gram72_run0_eq

def box18909_4_gram72 : Tree 12 := .close 11 0x21966195659461946453615265325491639153914391
private theorem box18909_4_gram72_checked : box18909_4_gram72.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram71_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram72_run (by decide +kernel)

private def box18909_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram71_right.bind (run row18909Orientation.signs 8 0x91656594619464536152653254916391))).map Grid.toRows)
private def box18909_4_gram73_run0 : Option (Grid 12) := box18909_4_gram73_run0Rows.map Grid.ofRows
private theorem box18909_4_gram73_run0_eq : (box18909_4_gram71_right.bind (run row18909Orientation.signs 8 0x91656594619464536152653254916391)) = box18909_4_gram73_run0 := by decide +kernel

private theorem box18909_4_gram73_run : box18909_4_gram71_right.bind (run row18909Orientation.signs 8 0x91656594619464536152653254916391) = box18909_4_gram73_run0 :=
  box18909_4_gram73_run0_eq

def box18909_4_gram73 : Tree 12 := .close 8 0x91656594619464536152653254916391
private theorem box18909_4_gram73_checked : box18909_4_gram73.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram71_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram73_run (by decide +kernel)

def box18909_4_gram71 : Tree 12 := .split 6 0x619465936493639292536390 1 9 (64949496595379) box18909_4_gram72 box18909_4_gram73
private theorem box18909_4_gram71_checked : box18909_4_gram71.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram70_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram71_run box18909_4_gram71_left_eq box18909_4_gram71_right_eq box18909_4_gram72_checked box18909_4_gram73_checked

private def box18909_4_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram70_right.bind (run row18909Orientation.signs 30 0x916561946472916261526532659163912130321042962196619476936593649372936193925372536392749142316390213032109253215353914391))).map Grid.toRows)
private def box18909_4_gram74_run0 : Option (Grid 12) := box18909_4_gram74_run0Rows.map Grid.ofRows
private theorem box18909_4_gram74_run0_eq : (box18909_4_gram70_right.bind (run row18909Orientation.signs 30 0x916561946472916261526532659163912130321042962196619476936593649372936193925372536392749142316390213032109253215353914391)) = box18909_4_gram74_run0 := by decide +kernel

private theorem box18909_4_gram74_run : box18909_4_gram70_right.bind (run row18909Orientation.signs 30 0x916561946472916261526532659163912130321042962196619476936593649372936193925372536392749142316390213032109253215353914391) = box18909_4_gram74_run0 :=
  box18909_4_gram74_run0_eq

def box18909_4_gram74 : Tree 12 := .close 30 0x916561946472916261526532659163912130321042962196619476936593649372936193925372536392749142316390213032109253215353914391
private theorem box18909_4_gram74_checked : box18909_4_gram74.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram70_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram74_run (by decide +kernel)

def box18909_4_gram70 : Tree 12 := .split 3 0x609292539051 3 9 (-37761787956357) box18909_4_gram71 box18909_4_gram74
private theorem box18909_4_gram70_checked : box18909_4_gram70.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram68_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram70_run box18909_4_gram70_left_eq box18909_4_gram70_right_eq box18909_4_gram71_checked box18909_4_gram74_checked

def box18909_4_gram68 : Tree 12 := .split 4 0x4391439554919031 5 9 (24512128835271) box18909_4_gram69 box18909_4_gram70
private theorem box18909_4_gram68_checked : box18909_4_gram68.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram60_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram68_run box18909_4_gram68_left_eq box18909_4_gram68_right_eq box18909_4_gram69_checked box18909_4_gram70_checked

def box18909_4_gram60 : Tree 12 := .split 0 0x0 1 9 (49267977706223) box18909_4_gram61 box18909_4_gram68
private theorem box18909_4_gram60_checked : box18909_4_gram60.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram36_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram60_run box18909_4_gram60_left_eq box18909_4_gram60_right_eq box18909_4_gram61_checked box18909_4_gram68_checked

def box18909_4_gram36 : Tree 12 := .split 0 0x0 3 9 (-57618635984804) box18909_4_gram37 box18909_4_gram60
theorem box18909_4_gram36_checked : box18909_4_gram36.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram36_run box18909_4_gram36_left_eq box18909_4_gram36_right_eq box18909_4_gram37_checked box18909_4_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
