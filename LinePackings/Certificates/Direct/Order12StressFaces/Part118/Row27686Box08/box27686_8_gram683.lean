module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram661_right.bind (run row27686Orientation.signs 4 0x9230954143755471))).map Grid.toRows)
private def box27686_8_gram683_run0 : Option (Grid 12) := box27686_8_gram683_run0Rows.map Grid.ofRows
private theorem box27686_8_gram683_run0_eq : (box27686_8_gram661_right.bind (run row27686Orientation.signs 4 0x9230954143755471)) = box27686_8_gram683_run0 := by decide +kernel

private theorem box27686_8_gram683_run : box27686_8_gram661_right.bind (run row27686Orientation.signs 4 0x9230954143755471) = box27686_8_gram683_run0 :=
  box27686_8_gram683_run0_eq

private def box27686_8_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram683_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram683_left : Option (Grid 12) := box27686_8_gram683_leftRows.map Grid.ofRows
private theorem box27686_8_gram683_left_eq : splitChild? row27686Orientation.signs box27686_8_gram683_run0 0 0 1 10 (135120817922785) false = box27686_8_gram683_left := by decide +kernel

private def box27686_8_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram683_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram683_right : Option (Grid 12) := box27686_8_gram683_rightRows.map Grid.ofRows
private theorem box27686_8_gram683_right_eq : splitChild? row27686Orientation.signs box27686_8_gram683_run0 0 0 1 10 (135120817922785) true = box27686_8_gram683_right := by decide +kernel

private def box27686_8_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram683_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_8_gram684_run0 : Option (Grid 12) := box27686_8_gram684_run0Rows.map Grid.ofRows
private theorem box27686_8_gram684_run0_eq : (box27686_8_gram683_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_8_gram684_run0 := by decide +kernel

private theorem box27686_8_gram684_run : box27686_8_gram683_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_8_gram684_run0 :=
  box27686_8_gram684_run0_eq

private def box27686_8_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram684_run0 0 0 3 7 (24712096802127) false).map Grid.toRows)
private def box27686_8_gram684_left : Option (Grid 12) := box27686_8_gram684_leftRows.map Grid.ofRows
private theorem box27686_8_gram684_left_eq : splitChild? row27686Orientation.signs box27686_8_gram684_run0 0 0 3 7 (24712096802127) false = box27686_8_gram684_left := by decide +kernel

private def box27686_8_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram684_run0 0 0 3 7 (24712096802127) true).map Grid.toRows)
private def box27686_8_gram684_right : Option (Grid 12) := box27686_8_gram684_rightRows.map Grid.ofRows
private theorem box27686_8_gram684_right_eq : splitChild? row27686Orientation.signs box27686_8_gram684_run0 0 0 3 7 (24712096802127) true = box27686_8_gram684_right := by decide +kernel

private def box27686_8_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram684_left.bind (run row27686Orientation.signs 10 0x2173213032102173213032102173213032707031))).map Grid.toRows)
private def box27686_8_gram685_run0 : Option (Grid 12) := box27686_8_gram685_run0Rows.map Grid.ofRows
private theorem box27686_8_gram685_run0_eq : (box27686_8_gram684_left.bind (run row27686Orientation.signs 10 0x2173213032102173213032102173213032707031)) = box27686_8_gram685_run0 := by decide +kernel

private theorem box27686_8_gram685_run : box27686_8_gram684_left.bind (run row27686Orientation.signs 10 0x2173213032102173213032102173213032707031) = box27686_8_gram685_run0 :=
  box27686_8_gram685_run0_eq

private def box27686_8_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram685_run0 0 0 1 7 (-76512878925349) false).map Grid.toRows)
private def box27686_8_gram685_left : Option (Grid 12) := box27686_8_gram685_leftRows.map Grid.ofRows
private theorem box27686_8_gram685_left_eq : splitChild? row27686Orientation.signs box27686_8_gram685_run0 0 0 1 7 (-76512878925349) false = box27686_8_gram685_left := by decide +kernel

private def box27686_8_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram685_run0 0 0 1 7 (-76512878925349) true).map Grid.toRows)
private def box27686_8_gram685_right : Option (Grid 12) := box27686_8_gram685_rightRows.map Grid.ofRows
private theorem box27686_8_gram685_right_eq : splitChild? row27686Orientation.signs box27686_8_gram685_run0 0 0 1 7 (-76512878925349) true = box27686_8_gram685_right := by decide +kernel

private def box27686_8_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram685_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273ba81b7818741b398b198a387b7949174b1939783817387a187419840b39884939873817380738471874184a0974087a3849352738173a073807398715371a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_8_gram686_run0 : Option (Grid 12) := box27686_8_gram686_run0Rows.map Grid.ofRows
private theorem box27686_8_gram686_run0_eq : (box27686_8_gram685_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273ba81b7818741b398b198a387b7949174b1939783817387a187419840b39884939873817380738471874184a0974087a3849352738173a073807398715371a34197314031327087a3914375a1a471a37143717031)) = box27686_8_gram686_run0 := by decide +kernel

private def box27686_8_gram686_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram686_run0.bind (run row27686Orientation.signs 14 0x52b6b2a3b573a273ba81b7818741b398b198a387b7949174b1939783))).map Grid.toRows)
private def box27686_8_gram686_run32 : Option (Grid 12) := box27686_8_gram686_run32Rows.map Grid.ofRows
private theorem box27686_8_gram686_run32_eq : (box27686_8_gram686_run0.bind (run row27686Orientation.signs 14 0x52b6b2a3b573a273ba81b7818741b398b198a387b7949174b1939783)) = box27686_8_gram686_run32 := by decide +kernel

private theorem box27686_8_gram686_run : box27686_8_gram685_left.bind (run row27686Orientation.signs 46 0x52b6b2a3b573a273ba81b7818741b398b198a387b7949174b1939783817387a187419840b39884939873817380738471874184a0974087a3849352738173a073807398715371a34197314031327087a3914375a1a471a37143717031) = box27686_8_gram686_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x52b6b2a3b573a273ba81b7818741b398b198a387b7949174b1939783817387a187419840b39884939873817380738471874184a0974087a3849352738173a073807398715371a34197314031327087a3914375a1a471a37143717031 box27686_8_gram686_run0_eq (box27686_8_gram686_run32_eq)

def box27686_8_gram686 : Tree 12 := .close 46 0x52b6b2a3b573a273ba81b7818741b398b198a387b7949174b1939783817387a187419840b39884939873817380738471874184a0974087a3849352738173a073807398715371a34197314031327087a3914375a1a471a37143717031
private theorem box27686_8_gram686_checked : box27686_8_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram685_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram686_run (by decide +kernel)

private def box27686_8_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram685_right.bind (run row27686Orientation.signs 32 0x98b696a5a6939562635296a1a62186219840321063b996b8b39861a592a390a3a2738273527381732173847187418041a6218621a9409840321061a58493a983a2738273817321738073a653635280918471874198409140321087a384938473527381732173a07380739543637298715471a3419731403132702130321087a32173914387a175a1a471a37153714371703121303210))).map Grid.toRows)
private def box27686_8_gram687_run0 : Option (Grid 12) := box27686_8_gram687_run0Rows.map Grid.ofRows
private theorem box27686_8_gram687_run0_eq : (box27686_8_gram685_right.bind (run row27686Orientation.signs 32 0x98b696a5a6939562635296a1a62186219840321063b996b8b39861a592a390a3a2738273527381732173847187418041a6218621a9409840321061a58493a983a2738273817321738073a653635280918471874198409140321087a384938473527381732173a07380739543637298715471a3419731403132702130321087a32173914387a175a1a471a37153714371703121303210)) = box27686_8_gram687_run0 := by decide +kernel

private def box27686_8_gram687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram687_run0.bind (run row27686Orientation.signs 32 0x98b696a5a6939562635296a1a62186219840321063b996b8b39861a592a390a3a2738273527381732173847187418041a6218621a9409840321061a58493a983a2738273817321738073a65363528091847187419840))).map Grid.toRows)
private def box27686_8_gram687_run32 : Option (Grid 12) := box27686_8_gram687_run32Rows.map Grid.ofRows
private theorem box27686_8_gram687_run32_eq : (box27686_8_gram687_run0.bind (run row27686Orientation.signs 32 0x98b696a5a6939562635296a1a62186219840321063b996b8b39861a592a390a3a2738273527381732173847187418041a6218621a9409840321061a58493a983a2738273817321738073a65363528091847187419840)) = box27686_8_gram687_run32 := by decide +kernel

private def box27686_8_gram687_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram687_run32.bind (run row27686Orientation.signs 11 0x98b696a5a6939562635296a1a62186219840321063b9))).map Grid.toRows)
private def box27686_8_gram687_run64 : Option (Grid 12) := box27686_8_gram687_run64Rows.map Grid.ofRows
private theorem box27686_8_gram687_run64_eq : (box27686_8_gram687_run32.bind (run row27686Orientation.signs 11 0x98b696a5a6939562635296a1a62186219840321063b9)) = box27686_8_gram687_run64 := by decide +kernel

private theorem box27686_8_gram687_run : box27686_8_gram685_right.bind (run row27686Orientation.signs 75 0x98b696a5a6939562635296a1a62186219840321063b996b8b39861a592a390a3a2738273527381732173847187418041a6218621a9409840321061a58493a983a2738273817321738073a653635280918471874198409140321087a384938473527381732173a07380739543637298715471a3419731403132702130321087a32173914387a175a1a471a37153714371703121303210) = box27686_8_gram687_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x98b696a5a6939562635296a1a62186219840321063b996b8b39861a592a390a3a2738273527381732173847187418041a6218621a9409840321061a58493a983a2738273817321738073a653635280918471874198409140321087a384938473527381732173a07380739543637298715471a3419731403132702130321087a32173914387a175a1a471a37153714371703121303210 box27686_8_gram687_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x98b696a5a6939562635296a1a62186219840321063b996b8b39861a592a390a3a2738273527381732173847187418041a6218621a9409840321061a58493a983a2738273817321738073a65363528091847187419840 box27686_8_gram687_run32_eq (box27686_8_gram687_run64_eq))

def box27686_8_gram687 : Tree 12 := .close 75 0x98b696a5a6939562635296a1a62186219840321063b996b8b39861a592a390a3a2738273527381732173847187418041a6218621a9409840321061a58493a983a2738273817321738073a653635280918471874198409140321087a384938473527381732173a07380739543637298715471a3419731403132702130321087a32173914387a175a1a471a37153714371703121303210
private theorem box27686_8_gram687_checked : box27686_8_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram685_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram687_run (by decide +kernel)

def box27686_8_gram685 : Tree 12 := .split 10 0x2173213032102173213032102173213032707031 1 7 (-76512878925349) box27686_8_gram686 box27686_8_gram687
private theorem box27686_8_gram685_checked : box27686_8_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram684_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram685_run box27686_8_gram685_left_eq box27686_8_gram685_right_eq box27686_8_gram686_checked box27686_8_gram687_checked

private def box27686_8_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram684_right.bind (run row27686Orientation.signs 4 0x9140a34140314371))).map Grid.toRows)
private def box27686_8_gram688_run0 : Option (Grid 12) := box27686_8_gram688_run0Rows.map Grid.ofRows
private theorem box27686_8_gram688_run0_eq : (box27686_8_gram684_right.bind (run row27686Orientation.signs 4 0x9140a34140314371)) = box27686_8_gram688_run0 := by decide +kernel

private theorem box27686_8_gram688_run : box27686_8_gram684_right.bind (run row27686Orientation.signs 4 0x9140a34140314371) = box27686_8_gram688_run0 :=
  box27686_8_gram688_run0_eq

private def box27686_8_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram688_run0 0 0 1 7 (-76512878925349) false).map Grid.toRows)
private def box27686_8_gram688_left : Option (Grid 12) := box27686_8_gram688_leftRows.map Grid.ofRows
private theorem box27686_8_gram688_left_eq : splitChild? row27686Orientation.signs box27686_8_gram688_run0 0 0 1 7 (-76512878925349) false = box27686_8_gram688_left := by decide +kernel

private def box27686_8_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram688_run0 0 0 1 7 (-76512878925349) true).map Grid.toRows)
private def box27686_8_gram688_right : Option (Grid 12) := box27686_8_gram688_rightRows.map Grid.ofRows
private theorem box27686_8_gram688_right_eq : splitChild? row27686Orientation.signs box27686_8_gram688_run0 0 0 1 7 (-76512878925349) true = box27686_8_gram688_right := by decide +kernel

private def box27686_8_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram688_left.bind (run row27686Orientation.signs 32 0xa983a341a490a190a94090a4a094a0849174a98397838073a091809184718741a341a490a940917487a38493a9839783a0739871a3419731403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_8_gram689_run0 : Option (Grid 12) := box27686_8_gram689_run0Rows.map Grid.ofRows
private theorem box27686_8_gram689_run0_eq : (box27686_8_gram688_left.bind (run row27686Orientation.signs 32 0xa983a341a490a190a94090a4a094a0849174a98397838073a091809184718741a341a490a940917487a38493a9839783a0739871a3419731403187a39143a471a37143717031)) = box27686_8_gram689_run0 := by decide +kernel

private def box27686_8_gram689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram689_run0.bind (run row27686Orientation.signs 3 0xa983a341a490))).map Grid.toRows)
private def box27686_8_gram689_run32 : Option (Grid 12) := box27686_8_gram689_run32Rows.map Grid.ofRows
private theorem box27686_8_gram689_run32_eq : (box27686_8_gram689_run0.bind (run row27686Orientation.signs 3 0xa983a341a490)) = box27686_8_gram689_run32 := by decide +kernel

private theorem box27686_8_gram689_run : box27686_8_gram688_left.bind (run row27686Orientation.signs 35 0xa983a341a490a190a94090a4a094a0849174a98397838073a091809184718741a341a490a940917487a38493a9839783a0739871a3419731403187a39143a471a37143717031) = box27686_8_gram689_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa983a341a490a190a94090a4a094a0849174a98397838073a091809184718741a341a490a940917487a38493a9839783a0739871a3419731403187a39143a471a37143717031 box27686_8_gram689_run0_eq (box27686_8_gram689_run32_eq)

def box27686_8_gram689 : Tree 12 := .close 35 0xa983a341a490a190a94090a4a094a0849174a98397838073a091809184718741a341a490a940917487a38493a9839783a0739871a3419731403187a39143a471a37143717031
private theorem box27686_8_gram689_checked : box27686_8_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram688_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram689_run (by decide +kernel)

private def box27686_8_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram688_right.bind (run row27686Orientation.signs 32 0x9673976396726372763276919731321063b996b8b39861a5917492a3978387a1a6218621a9409840914061a5a2738273817321738073a6537653635284718741321084935273817321738471874184a09810321087a38493a9832173a073807363729871a34197314031327087a3914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_8_gram690_run0 : Option (Grid 12) := box27686_8_gram690_run0Rows.map Grid.ofRows
private theorem box27686_8_gram690_run0_eq : (box27686_8_gram688_right.bind (run row27686Orientation.signs 32 0x9673976396726372763276919731321063b996b8b39861a5917492a3978387a1a6218621a9409840914061a5a2738273817321738073a6537653635284718741321084935273817321738471874184a09810321087a38493a9832173a073807363729871a34197314031327087a3914375a1a471a371537143717031)) = box27686_8_gram690_run0 := by decide +kernel

private def box27686_8_gram690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram690_run0.bind (run row27686Orientation.signs 30 0x9673976396726372763276919731321063b996b8b39861a5917492a3978387a1a6218621a9409840914061a5a2738273817321738073a65376536352))).map Grid.toRows)
private def box27686_8_gram690_run32 : Option (Grid 12) := box27686_8_gram690_run32Rows.map Grid.ofRows
private theorem box27686_8_gram690_run32_eq : (box27686_8_gram690_run0.bind (run row27686Orientation.signs 30 0x9673976396726372763276919731321063b996b8b39861a5917492a3978387a1a6218621a9409840914061a5a2738273817321738073a65376536352)) = box27686_8_gram690_run32 := by decide +kernel

private theorem box27686_8_gram690_run : box27686_8_gram688_right.bind (run row27686Orientation.signs 62 0x9673976396726372763276919731321063b996b8b39861a5917492a3978387a1a6218621a9409840914061a5a2738273817321738073a6537653635284718741321084935273817321738471874184a09810321087a38493a9832173a073807363729871a34197314031327087a3914375a1a471a371537143717031) = box27686_8_gram690_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x9673976396726372763276919731321063b996b8b39861a5917492a3978387a1a6218621a9409840914061a5a2738273817321738073a6537653635284718741321084935273817321738471874184a09810321087a38493a9832173a073807363729871a34197314031327087a3914375a1a471a371537143717031 box27686_8_gram690_run0_eq (box27686_8_gram690_run32_eq)

def box27686_8_gram690 : Tree 12 := .close 62 0x9673976396726372763276919731321063b996b8b39861a5917492a3978387a1a6218621a9409840914061a5a2738273817321738073a6537653635284718741321084935273817321738471874184a09810321087a38493a9832173a073807363729871a34197314031327087a3914375a1a471a371537143717031
private theorem box27686_8_gram690_checked : box27686_8_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram688_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram690_run (by decide +kernel)

def box27686_8_gram688 : Tree 12 := .split 4 0x9140a34140314371 1 7 (-76512878925349) box27686_8_gram689 box27686_8_gram690
private theorem box27686_8_gram688_checked : box27686_8_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram684_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram688_run box27686_8_gram688_left_eq box27686_8_gram688_right_eq box27686_8_gram689_checked box27686_8_gram690_checked

def box27686_8_gram684 : Tree 12 := .split 2 0x75a1a471 3 7 (24712096802127) box27686_8_gram685 box27686_8_gram688
private theorem box27686_8_gram684_checked : box27686_8_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram683_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram684_run box27686_8_gram684_left_eq box27686_8_gram684_right_eq box27686_8_gram685_checked box27686_8_gram688_checked

private def box27686_8_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram683_right.bind (run row27686Orientation.signs 3 0x61a575a1a941))).map Grid.toRows)
private def box27686_8_gram691_run0 : Option (Grid 12) := box27686_8_gram691_run0Rows.map Grid.ofRows
private theorem box27686_8_gram691_run0_eq : (box27686_8_gram683_right.bind (run row27686Orientation.signs 3 0x61a575a1a941)) = box27686_8_gram691_run0 := by decide +kernel

private theorem box27686_8_gram691_run : box27686_8_gram683_right.bind (run row27686Orientation.signs 3 0x61a575a1a941) = box27686_8_gram691_run0 :=
  box27686_8_gram691_run0_eq

private def box27686_8_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram691_run0 0 0 3 7 (24712096802127) false).map Grid.toRows)
private def box27686_8_gram691_left : Option (Grid 12) := box27686_8_gram691_leftRows.map Grid.ofRows
private theorem box27686_8_gram691_left_eq : splitChild? row27686Orientation.signs box27686_8_gram691_run0 0 0 3 7 (24712096802127) false = box27686_8_gram691_left := by decide +kernel

private def box27686_8_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram691_run0 0 0 3 7 (24712096802127) true).map Grid.toRows)
private def box27686_8_gram691_right : Option (Grid 12) := box27686_8_gram691_rightRows.map Grid.ofRows
private theorem box27686_8_gram691_right_eq : splitChild? row27686Orientation.signs box27686_8_gram691_run0 0 0 3 7 (24712096802127) true = box27686_8_gram691_right := by decide +kernel

private theorem box27686_8_gram692_run : box27686_8_gram691_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram691_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram691_left

private def box27686_8_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram691_left 0 0 1 7 (-76512878925349) false).map Grid.toRows)
private def box27686_8_gram692_left : Option (Grid 12) := box27686_8_gram692_leftRows.map Grid.ofRows
private theorem box27686_8_gram692_left_eq : splitChild? row27686Orientation.signs box27686_8_gram691_left 0 0 1 7 (-76512878925349) false = box27686_8_gram692_left := by decide +kernel

private def box27686_8_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram691_left 0 0 1 7 (-76512878925349) true).map Grid.toRows)
private def box27686_8_gram692_right : Option (Grid 12) := box27686_8_gram692_rightRows.map Grid.ofRows
private theorem box27686_8_gram692_right_eq : splitChild? row27686Orientation.signs box27686_8_gram691_left 0 0 1 7 (-76512878925349) true = box27686_8_gram692_right := by decide +kernel

private def box27686_8_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram692_left.bind (run row27686Orientation.signs 17 0x8073615287a3a273527321739731503140313270914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_8_gram693_run0 : Option (Grid 12) := box27686_8_gram693_run0Rows.map Grid.ofRows
private theorem box27686_8_gram693_run0_eq : (box27686_8_gram692_left.bind (run row27686Orientation.signs 17 0x8073615287a3a273527321739731503140313270914375a1a471a371537143717031)) = box27686_8_gram693_run0 := by decide +kernel

private theorem box27686_8_gram693_run : box27686_8_gram692_left.bind (run row27686Orientation.signs 17 0x8073615287a3a273527321739731503140313270914375a1a471a371537143717031) = box27686_8_gram693_run0 :=
  box27686_8_gram693_run0_eq

private def box27686_8_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram693_run0 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram693_left : Option (Grid 12) := box27686_8_gram693_leftRows.map Grid.ofRows
private theorem box27686_8_gram693_left_eq : splitChild? row27686Orientation.signs box27686_8_gram693_run0 0 0 1 10 (146842405722272) false = box27686_8_gram693_left := by decide +kernel

private def box27686_8_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram693_run0 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram693_right : Option (Grid 12) := box27686_8_gram693_rightRows.map Grid.ofRows
private theorem box27686_8_gram693_right_eq : splitChild? row27686Orientation.signs box27686_8_gram693_run0 0 0 1 10 (146842405722272) true = box27686_8_gram693_right := by decide +kernel

private def box27686_8_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram693_left.bind (run row27686Orientation.signs 32 0x96b898b696a5957396719571a6218621a94061a5917482a390a3a98397839873827381735371a341a621a9409740981061a5a67587a380a3a273a07376a275a1a471a371a341a621))).map Grid.toRows)
private def box27686_8_gram694_run0 : Option (Grid 12) := box27686_8_gram694_run0Rows.map Grid.ofRows
private theorem box27686_8_gram694_run0_eq : (box27686_8_gram693_left.bind (run row27686Orientation.signs 32 0x96b898b696a5957396719571a6218621a94061a5917482a390a3a98397839873827381735371a341a621a9409740981061a5a67587a380a3a273a07376a275a1a471a371a341a621)) = box27686_8_gram694_run0 := by decide +kernel

private def box27686_8_gram694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram694_run0.bind (run row27686Orientation.signs 4 0x96b898b696a59573))).map Grid.toRows)
private def box27686_8_gram694_run32 : Option (Grid 12) := box27686_8_gram694_run32Rows.map Grid.ofRows
private theorem box27686_8_gram694_run32_eq : (box27686_8_gram694_run0.bind (run row27686Orientation.signs 4 0x96b898b696a59573)) = box27686_8_gram694_run32 := by decide +kernel

private theorem box27686_8_gram694_run : box27686_8_gram693_left.bind (run row27686Orientation.signs 36 0x96b898b696a5957396719571a6218621a94061a5917482a390a3a98397839873827381735371a341a621a9409740981061a5a67587a380a3a273a07376a275a1a471a371a341a621) = box27686_8_gram694_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x96b898b696a5957396719571a6218621a94061a5917482a390a3a98397839873827381735371a341a621a9409740981061a5a67587a380a3a273a07376a275a1a471a371a341a621 box27686_8_gram694_run0_eq (box27686_8_gram694_run32_eq)

def box27686_8_gram694 : Tree 12 := .close 36 0x96b898b696a5957396719571a6218621a94061a5917482a390a3a98397839873827381735371a341a621a9409740981061a5a67587a380a3a273a07376a275a1a471a371a341a621
private theorem box27686_8_gram694_checked : box27686_8_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram693_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram694_run (by decide +kernel)

private def box27686_8_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram693_right.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740914061a590a38273217376a2a0515031a62132a0a940984061a587a38493a27384715371a051a341a621984084a761a5a675a273507387a175a182a1a471a341))).map Grid.toRows)
private def box27686_8_gram695_run0 : Option (Grid 12) := box27686_8_gram695_run0Rows.map Grid.ofRows
private theorem box27686_8_gram695_run0_eq : (box27686_8_gram693_right.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740914061a590a38273217376a2a0515031a62132a0a940984061a587a38493a27384715371a051a341a621984084a761a5a675a273507387a175a182a1a471a341)) = box27686_8_gram695_run0 := by decide +kernel

private def box27686_8_gram695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram695_run0.bind (run row27686Orientation.signs 8 0x86b996b898b698739671862176219740))).map Grid.toRows)
private def box27686_8_gram695_run32 : Option (Grid 12) := box27686_8_gram695_run32Rows.map Grid.ofRows
private theorem box27686_8_gram695_run32_eq : (box27686_8_gram695_run0.bind (run row27686Orientation.signs 8 0x86b996b898b698739671862176219740)) = box27686_8_gram695_run32 := by decide +kernel

private theorem box27686_8_gram695_run : box27686_8_gram693_right.bind (run row27686Orientation.signs 40 0x86b996b898b698739671862176219740914061a590a38273217376a2a0515031a62132a0a940984061a587a38493a27384715371a051a341a621984084a761a5a675a273507387a175a182a1a471a341) = box27686_8_gram695_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b698739671862176219740914061a590a38273217376a2a0515031a62132a0a940984061a587a38493a27384715371a051a341a621984084a761a5a675a273507387a175a182a1a471a341 box27686_8_gram695_run0_eq (box27686_8_gram695_run32_eq)

def box27686_8_gram695 : Tree 12 := .close 40 0x86b996b898b698739671862176219740914061a590a38273217376a2a0515031a62132a0a940984061a587a38493a27384715371a051a341a621984084a761a5a675a273507387a175a182a1a471a341
private theorem box27686_8_gram695_checked : box27686_8_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram693_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram695_run (by decide +kernel)

def box27686_8_gram693 : Tree 12 := .split 17 0x8073615287a3a273527321739731503140313270914375a1a471a371537143717031 1 10 (146842405722272) box27686_8_gram694 box27686_8_gram695
private theorem box27686_8_gram693_checked : box27686_8_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram692_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram693_run box27686_8_gram693_left_eq box27686_8_gram693_right_eq box27686_8_gram694_checked box27686_8_gram695_checked

private def box27686_8_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram692_right.bind (run row27686Orientation.signs 32 0x63a996b898b6637575a3a983a653a3827632967182618621984086b963b9b39884a798b661a5849321738732809196718261a6218621762163219840321086b998b661a52173809196718261a62186217621a940321086b998b661a5a2738273217396718261a051a62186217621321061a5a27382732173a621321061a5a2732173507376a2a6219840321075a38493a2732173615297419731984091402130321084a787a384935273217380739853954363728571a34150314031327087a375a3914387a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_8_gram696_run0 : Option (Grid 12) := box27686_8_gram696_run0Rows.map Grid.ofRows
private theorem box27686_8_gram696_run0_eq : (box27686_8_gram692_right.bind (run row27686Orientation.signs 32 0x63a996b898b6637575a3a983a653a3827632967182618621984086b963b9b39884a798b661a5849321738732809196718261a6218621762163219840321086b998b661a52173809196718261a62186217621a940321086b998b661a5a2738273217396718261a051a62186217621321061a5a27382732173a621321061a5a2732173507376a2a6219840321075a38493a2732173615297419731984091402130321084a787a384935273217380739853954363728571a34150314031327087a375a3914387a1a4715471a371537143717031)) = box27686_8_gram696_run0 := by decide +kernel

private def box27686_8_gram696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram696_run0.bind (run row27686Orientation.signs 32 0x63a996b898b6637575a3a983a653a3827632967182618621984086b963b9b39884a798b661a5849321738732809196718261a6218621762163219840321086b998b661a52173809196718261a62186217621a940321086b998b661a5a2738273217396718261a051a62186217621321061a5a27382732173a621321061a5a2732173507376a2a6219840321075a38493a273))).map Grid.toRows)
private def box27686_8_gram696_run32 : Option (Grid 12) := box27686_8_gram696_run32Rows.map Grid.ofRows
private theorem box27686_8_gram696_run32_eq : (box27686_8_gram696_run0.bind (run row27686Orientation.signs 32 0x63a996b898b6637575a3a983a653a3827632967182618621984086b963b9b39884a798b661a5849321738732809196718261a6218621762163219840321086b998b661a52173809196718261a62186217621a940321086b998b661a5a2738273217396718261a051a62186217621321061a5a27382732173a621321061a5a2732173507376a2a6219840321075a38493a273)) = box27686_8_gram696_run32 := by decide +kernel

private def box27686_8_gram696_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram696_run32.bind (run row27686Orientation.signs 32 0x63a996b898b6637575a3a983a653a3827632967182618621984086b963b9b39884a798b661a5849321738732809196718261a6218621762163219840321086b998b661a52173809196718261a62186217621))).map Grid.toRows)
private def box27686_8_gram696_run64 : Option (Grid 12) := box27686_8_gram696_run64Rows.map Grid.ofRows
private theorem box27686_8_gram696_run64_eq : (box27686_8_gram696_run32.bind (run row27686Orientation.signs 32 0x63a996b898b6637575a3a983a653a3827632967182618621984086b963b9b39884a798b661a5849321738732809196718261a6218621762163219840321086b998b661a52173809196718261a62186217621)) = box27686_8_gram696_run64 := by decide +kernel

private def box27686_8_gram696_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram696_run64.bind (run row27686Orientation.signs 9 0x63a996b898b6637575a3a983a653a3827632))).map Grid.toRows)
private def box27686_8_gram696_run96 : Option (Grid 12) := box27686_8_gram696_run96Rows.map Grid.ofRows
private theorem box27686_8_gram696_run96_eq : (box27686_8_gram696_run64.bind (run row27686Orientation.signs 9 0x63a996b898b6637575a3a983a653a3827632)) = box27686_8_gram696_run96 := by decide +kernel

private theorem box27686_8_gram696_run : box27686_8_gram692_right.bind (run row27686Orientation.signs 105 0x63a996b898b6637575a3a983a653a3827632967182618621984086b963b9b39884a798b661a5849321738732809196718261a6218621762163219840321086b998b661a52173809196718261a62186217621a940321086b998b661a5a2738273217396718261a051a62186217621321061a5a27382732173a621321061a5a2732173507376a2a6219840321075a38493a2732173615297419731984091402130321084a787a384935273217380739853954363728571a34150314031327087a375a3914387a1a4715471a371537143717031) = box27686_8_gram696_run96 :=
  run_from_eq row27686Orientation.signs 32 73 0x63a996b898b6637575a3a983a653a3827632967182618621984086b963b9b39884a798b661a5849321738732809196718261a6218621762163219840321086b998b661a52173809196718261a62186217621a940321086b998b661a5a2738273217396718261a051a62186217621321061a5a27382732173a621321061a5a2732173507376a2a6219840321075a38493a2732173615297419731984091402130321084a787a384935273217380739853954363728571a34150314031327087a375a3914387a1a4715471a371537143717031 box27686_8_gram696_run0_eq (run_from_eq row27686Orientation.signs 32 41 0x63a996b898b6637575a3a983a653a3827632967182618621984086b963b9b39884a798b661a5849321738732809196718261a6218621762163219840321086b998b661a52173809196718261a62186217621a940321086b998b661a5a2738273217396718261a051a62186217621321061a5a27382732173a621321061a5a2732173507376a2a6219840321075a38493a273 box27686_8_gram696_run32_eq (run_from_eq row27686Orientation.signs 32 9 0x63a996b898b6637575a3a983a653a3827632967182618621984086b963b9b39884a798b661a5849321738732809196718261a6218621762163219840321086b998b661a52173809196718261a62186217621 box27686_8_gram696_run64_eq (box27686_8_gram696_run96_eq)))

def box27686_8_gram696 : Tree 12 := .close 105 0x63a996b898b6637575a3a983a653a3827632967182618621984086b963b9b39884a798b661a5849321738732809196718261a6218621762163219840321086b998b661a52173809196718261a62186217621a940321086b998b661a5a2738273217396718261a051a62186217621321061a5a27382732173a621321061a5a2732173507376a2a6219840321075a38493a2732173615297419731984091402130321084a787a384935273217380739853954363728571a34150314031327087a375a3914387a1a4715471a371537143717031
private theorem box27686_8_gram696_checked : box27686_8_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram692_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram696_run (by decide +kernel)

def box27686_8_gram692 : Tree 12 := .split 0 0x0 1 7 (-76512878925349) box27686_8_gram693 box27686_8_gram696
private theorem box27686_8_gram692_checked : box27686_8_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram691_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram692_run box27686_8_gram692_left_eq box27686_8_gram692_right_eq box27686_8_gram693_checked box27686_8_gram696_checked

private def box27686_8_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram691_right.bind (run row27686Orientation.signs 5 0x857387a3a34140314371))).map Grid.toRows)
private def box27686_8_gram697_run0 : Option (Grid 12) := box27686_8_gram697_run0Rows.map Grid.ofRows
private theorem box27686_8_gram697_run0_eq : (box27686_8_gram691_right.bind (run row27686Orientation.signs 5 0x857387a3a34140314371)) = box27686_8_gram697_run0 := by decide +kernel

private theorem box27686_8_gram697_run : box27686_8_gram691_right.bind (run row27686Orientation.signs 5 0x857387a3a34140314371) = box27686_8_gram697_run0 :=
  box27686_8_gram697_run0_eq

private def box27686_8_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram697_run0 0 0 1 7 (-76512878925349) false).map Grid.toRows)
private def box27686_8_gram697_left : Option (Grid 12) := box27686_8_gram697_leftRows.map Grid.ofRows
private theorem box27686_8_gram697_left_eq : splitChild? row27686Orientation.signs box27686_8_gram697_run0 0 0 1 7 (-76512878925349) false = box27686_8_gram697_left := by decide +kernel

private def box27686_8_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram697_run0 0 0 1 7 (-76512878925349) true).map Grid.toRows)
private def box27686_8_gram697_right : Option (Grid 12) := box27686_8_gram697_rightRows.map Grid.ofRows
private theorem box27686_8_gram697_right_eq : splitChild? row27686Orientation.signs box27686_8_gram697_run0 0 0 1 7 (-76512878925349) true = box27686_8_gram697_right := by decide +kernel

private def box27686_8_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram697_left.bind (run row27686Orientation.signs 32 0x9840847184a787938493a9409840974084a787a38493a2732173a07380736372a341973140313270984084a787a3849380735073985395439143a4715471a371537143717031))).map Grid.toRows)
private def box27686_8_gram698_run0 : Option (Grid 12) := box27686_8_gram698_run0Rows.map Grid.ofRows
private theorem box27686_8_gram698_run0_eq : (box27686_8_gram697_left.bind (run row27686Orientation.signs 32 0x9840847184a787938493a9409840974084a787a38493a2732173a07380736372a341973140313270984084a787a3849380735073985395439143a4715471a371537143717031)) = box27686_8_gram698_run0 := by decide +kernel

private def box27686_8_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram698_run0.bind (run row27686Orientation.signs 3 0x9840847184a7))).map Grid.toRows)
private def box27686_8_gram698_run32 : Option (Grid 12) := box27686_8_gram698_run32Rows.map Grid.ofRows
private theorem box27686_8_gram698_run32_eq : (box27686_8_gram698_run0.bind (run row27686Orientation.signs 3 0x9840847184a7)) = box27686_8_gram698_run32 := by decide +kernel

private theorem box27686_8_gram698_run : box27686_8_gram697_left.bind (run row27686Orientation.signs 35 0x9840847184a787938493a9409840974084a787a38493a2732173a07380736372a341973140313270984084a787a3849380735073985395439143a4715471a371537143717031) = box27686_8_gram698_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x9840847184a787938493a9409840974084a787a38493a2732173a07380736372a341973140313270984084a787a3849380735073985395439143a4715471a371537143717031 box27686_8_gram698_run0_eq (box27686_8_gram698_run32_eq)

private def box27686_8_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram698_run32 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram698_left : Option (Grid 12) := box27686_8_gram698_leftRows.map Grid.ofRows
private theorem box27686_8_gram698_left_eq : splitChild? row27686Orientation.signs box27686_8_gram698_run32 0 0 1 10 (146842405722272) false = box27686_8_gram698_left := by decide +kernel

private def box27686_8_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram698_run32 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram698_right : Option (Grid 12) := box27686_8_gram698_rightRows.map Grid.ofRows
private theorem box27686_8_gram698_right_eq : splitChild? row27686Orientation.signs box27686_8_gram698_run32 0 0 1 10 (146842405722272) true = box27686_8_gram698_right := by decide +kernel

private def box27686_8_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram698_left.bind (run row27686Orientation.signs 32 0x21b6b1a561a5ba65b2a3b193b573ba92b792ba32a621b39861a5b794917498a3a98397839873a341a62192a0a490a94061a587a392a390a3a983a273a07375a1a471a371a051a341a621))).map Grid.toRows)
private def box27686_8_gram699_run0 : Option (Grid 12) := box27686_8_gram699_run0Rows.map Grid.ofRows
private theorem box27686_8_gram699_run0_eq : (box27686_8_gram698_left.bind (run row27686Orientation.signs 32 0x21b6b1a561a5ba65b2a3b193b573ba92b792ba32a621b39861a5b794917498a3a98397839873a341a62192a0a490a94061a587a392a390a3a983a273a07375a1a471a371a051a341a621)) = box27686_8_gram699_run0 := by decide +kernel

private def box27686_8_gram699_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram699_run0.bind (run row27686Orientation.signs 5 0x21b6b1a561a5ba65b2a3))).map Grid.toRows)
private def box27686_8_gram699_run32 : Option (Grid 12) := box27686_8_gram699_run32Rows.map Grid.ofRows
private theorem box27686_8_gram699_run32_eq : (box27686_8_gram699_run0.bind (run row27686Orientation.signs 5 0x21b6b1a561a5ba65b2a3)) = box27686_8_gram699_run32 := by decide +kernel

private theorem box27686_8_gram699_run : box27686_8_gram698_left.bind (run row27686Orientation.signs 37 0x21b6b1a561a5ba65b2a3b193b573ba92b792ba32a621b39861a5b794917498a3a98397839873a341a62192a0a490a94061a587a392a390a3a983a273a07375a1a471a371a051a341a621) = box27686_8_gram699_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x21b6b1a561a5ba65b2a3b193b573ba92b792ba32a621b39861a5b794917498a3a98397839873a341a62192a0a490a94061a587a392a390a3a983a273a07375a1a471a371a051a341a621 box27686_8_gram699_run0_eq (box27686_8_gram699_run32_eq)

def box27686_8_gram699 : Tree 12 := .close 37 0x21b6b1a561a5ba65b2a3b193b573ba92b792ba32a621b39861a5b794917498a3a98397839873a341a62192a0a490a94061a587a392a390a3a983a273a07375a1a471a371a051a341a621
private theorem box27686_8_gram699_checked : box27686_8_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram698_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram699_run (by decide +kernel)

private def box27686_8_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram698_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69873967186217621632132a09740914061a590a3a2738273217376a2a62132a0a94061a587a38793a983a2732173a073a341a62132a061a5a273a073a471a051a341))).map Grid.toRows)
private def box27686_8_gram700_run0 : Option (Grid 12) := box27686_8_gram700_run0Rows.map Grid.ofRows
private theorem box27686_8_gram700_run0_eq : (box27686_8_gram698_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69873967186217621632132a09740914061a590a3a2738273217376a2a62132a0a94061a587a38793a983a2732173a073a341a62132a061a5a273a073a471a051a341)) = box27686_8_gram700_run0 := by decide +kernel

private def box27686_8_gram700_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram700_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69873))).map Grid.toRows)
private def box27686_8_gram700_run32 : Option (Grid 12) := box27686_8_gram700_run32Rows.map Grid.ofRows
private theorem box27686_8_gram700_run32_eq : (box27686_8_gram700_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69873)) = box27686_8_gram700_run32 := by decide +kernel

private theorem box27686_8_gram700_run : box27686_8_gram698_right.bind (run row27686Orientation.signs 37 0x63b996b8b39898b69873967186217621632132a09740914061a590a3a2738273217376a2a62132a0a94061a587a38793a983a2732173a073a341a62132a061a5a273a073a471a051a341) = box27686_8_gram700_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39898b69873967186217621632132a09740914061a590a3a2738273217376a2a62132a0a94061a587a38793a983a2732173a073a341a62132a061a5a273a073a471a051a341 box27686_8_gram700_run0_eq (box27686_8_gram700_run32_eq)

def box27686_8_gram700 : Tree 12 := .close 37 0x63b996b8b39898b69873967186217621632132a09740914061a590a3a2738273217376a2a62132a0a94061a587a38793a983a2732173a073a341a62132a061a5a273a073a471a051a341
private theorem box27686_8_gram700_checked : box27686_8_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram698_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram700_run (by decide +kernel)

def box27686_8_gram698 : Tree 12 := .split 35 0x9840847184a787938493a9409840974084a787a38493a2732173a07380736372a341973140313270984084a787a3849380735073985395439143a4715471a371537143717031 1 10 (146842405722272) box27686_8_gram699 box27686_8_gram700
private theorem box27686_8_gram698_checked : box27686_8_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram697_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram698_run box27686_8_gram698_left_eq box27686_8_gram698_right_eq box27686_8_gram699_checked box27686_8_gram700_checked

private def box27686_8_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram697_right.bind (run row27686Orientation.signs 32 0x61a58493a273217376a25031a6219840321061a5849321738073a6536352a940321084a787a3a27352732173a073507363725371a34197314031327098539543914387a175a18571a4715471537143717031))).map Grid.toRows)
private def box27686_8_gram701_run0 : Option (Grid 12) := box27686_8_gram701_run0Rows.map Grid.ofRows
private theorem box27686_8_gram701_run0_eq : (box27686_8_gram697_right.bind (run row27686Orientation.signs 32 0x61a58493a273217376a25031a6219840321061a5849321738073a6536352a940321084a787a3a27352732173a073507363725371a34197314031327098539543914387a175a18571a4715471537143717031)) = box27686_8_gram701_run0 := by decide +kernel

private def box27686_8_gram701_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram701_run0.bind (run row27686Orientation.signs 9 0x61a58493a273217376a25031a62198403210))).map Grid.toRows)
private def box27686_8_gram701_run32 : Option (Grid 12) := box27686_8_gram701_run32Rows.map Grid.ofRows
private theorem box27686_8_gram701_run32_eq : (box27686_8_gram701_run0.bind (run row27686Orientation.signs 9 0x61a58493a273217376a25031a62198403210)) = box27686_8_gram701_run32 := by decide +kernel

private theorem box27686_8_gram701_run : box27686_8_gram697_right.bind (run row27686Orientation.signs 41 0x61a58493a273217376a25031a6219840321061a5849321738073a6536352a940321084a787a3a27352732173a073507363725371a34197314031327098539543914387a175a18571a4715471537143717031) = box27686_8_gram701_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x61a58493a273217376a25031a6219840321061a5849321738073a6536352a940321084a787a3a27352732173a073507363725371a34197314031327098539543914387a175a18571a4715471537143717031 box27686_8_gram701_run0_eq (box27686_8_gram701_run32_eq)

private def box27686_8_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram701_run32 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram701_left : Option (Grid 12) := box27686_8_gram701_leftRows.map Grid.ofRows
private theorem box27686_8_gram701_left_eq : splitChild? row27686Orientation.signs box27686_8_gram701_run32 0 0 1 10 (146842405722272) false = box27686_8_gram701_left := by decide +kernel

private def box27686_8_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram701_run32 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram701_right : Option (Grid 12) := box27686_8_gram701_rightRows.map Grid.ofRows
private theorem box27686_8_gram701_right_eq : splitChild? row27686Orientation.signs box27686_8_gram701_run32 0 0 1 10 (146842405722272) true = box27686_8_gram701_right := by decide +kernel

private def box27686_8_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram701_left.bind (run row27686Orientation.signs 29 0x63b996b8b39898b686a59873857396718571a6217621632132a098409740914084a761a597a387a390a380a3a983a27375a1a371a051a341a621))).map Grid.toRows)
private def box27686_8_gram702_run0 : Option (Grid 12) := box27686_8_gram702_run0Rows.map Grid.ofRows
private theorem box27686_8_gram702_run0_eq : (box27686_8_gram701_left.bind (run row27686Orientation.signs 29 0x63b996b8b39898b686a59873857396718571a6217621632132a098409740914084a761a597a387a390a380a3a983a27375a1a371a051a341a621)) = box27686_8_gram702_run0 := by decide +kernel

private theorem box27686_8_gram702_run : box27686_8_gram701_left.bind (run row27686Orientation.signs 29 0x63b996b8b39898b686a59873857396718571a6217621632132a098409740914084a761a597a387a390a380a3a983a27375a1a371a051a341a621) = box27686_8_gram702_run0 :=
  box27686_8_gram702_run0_eq

def box27686_8_gram702 : Tree 12 := .close 29 0x63b996b8b39898b686a59873857396718571a6217621632132a098409740914084a761a597a387a390a380a3a983a27375a1a371a051a341a621
private theorem box27686_8_gram702_checked : box27686_8_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram701_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram702_run (by decide +kernel)

private def box27686_8_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram701_right.bind (run row27686Orientation.signs 32 0x98b696a586a595a3a69398738573a953a382956287329671826197317621632192a032a0a94098409740914086b998b661a587a392a390a38493a273827352732173914396715371a651a051a341504197314031a6218621762132a0a9409840914084a743a761a587a390a3a27382732173a073807387a175a154a182a1a471a651a051a341a6213210))).map Grid.toRows)
private def box27686_8_gram703_run0 : Option (Grid 12) := box27686_8_gram703_run0Rows.map Grid.ofRows
private theorem box27686_8_gram703_run0_eq : (box27686_8_gram701_right.bind (run row27686Orientation.signs 32 0x98b696a586a595a3a69398738573a953a382956287329671826197317621632192a032a0a94098409740914086b998b661a587a392a390a38493a273827352732173914396715371a651a051a341504197314031a6218621762132a0a9409840914084a743a761a587a390a3a27382732173a073807387a175a154a182a1a471a651a051a341a6213210)) = box27686_8_gram703_run0 := by decide +kernel

private def box27686_8_gram703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram703_run0.bind (run row27686Orientation.signs 32 0x98b696a586a595a3a69398738573a953a382956287329671826197317621632192a032a0a94098409740914086b998b661a587a392a390a38493a273827352732173914396715371a651))).map Grid.toRows)
private def box27686_8_gram703_run32 : Option (Grid 12) := box27686_8_gram703_run32Rows.map Grid.ofRows
private theorem box27686_8_gram703_run32_eq : (box27686_8_gram703_run0.bind (run row27686Orientation.signs 32 0x98b696a586a595a3a69398738573a953a382956287329671826197317621632192a032a0a94098409740914086b998b661a587a392a390a38493a273827352732173914396715371a651)) = box27686_8_gram703_run32 := by decide +kernel

private def box27686_8_gram703_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram703_run32.bind (run row27686Orientation.signs 5 0x98b696a586a595a3a693))).map Grid.toRows)
private def box27686_8_gram703_run64 : Option (Grid 12) := box27686_8_gram703_run64Rows.map Grid.ofRows
private theorem box27686_8_gram703_run64_eq : (box27686_8_gram703_run32.bind (run row27686Orientation.signs 5 0x98b696a586a595a3a693)) = box27686_8_gram703_run64 := by decide +kernel

private theorem box27686_8_gram703_run : box27686_8_gram701_right.bind (run row27686Orientation.signs 69 0x98b696a586a595a3a69398738573a953a382956287329671826197317621632192a032a0a94098409740914086b998b661a587a392a390a38493a273827352732173914396715371a651a051a341504197314031a6218621762132a0a9409840914084a743a761a587a390a3a27382732173a073807387a175a154a182a1a471a651a051a341a6213210) = box27686_8_gram703_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x98b696a586a595a3a69398738573a953a382956287329671826197317621632192a032a0a94098409740914086b998b661a587a392a390a38493a273827352732173914396715371a651a051a341504197314031a6218621762132a0a9409840914084a743a761a587a390a3a27382732173a073807387a175a154a182a1a471a651a051a341a6213210 box27686_8_gram703_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x98b696a586a595a3a69398738573a953a382956287329671826197317621632192a032a0a94098409740914086b998b661a587a392a390a38493a273827352732173914396715371a651 box27686_8_gram703_run32_eq (box27686_8_gram703_run64_eq))

def box27686_8_gram703 : Tree 12 := .close 69 0x98b696a586a595a3a69398738573a953a382956287329671826197317621632192a032a0a94098409740914086b998b661a587a392a390a38493a273827352732173914396715371a651a051a341504197314031a6218621762132a0a9409840914084a743a761a587a390a3a27382732173a073807387a175a154a182a1a471a651a051a341a6213210
private theorem box27686_8_gram703_checked : box27686_8_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram701_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram703_run (by decide +kernel)

def box27686_8_gram701 : Tree 12 := .split 41 0x61a58493a273217376a25031a6219840321061a5849321738073a6536352a940321084a787a3a27352732173a073507363725371a34197314031327098539543914387a175a18571a4715471537143717031 1 10 (146842405722272) box27686_8_gram702 box27686_8_gram703
private theorem box27686_8_gram701_checked : box27686_8_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram697_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram701_run box27686_8_gram701_left_eq box27686_8_gram701_right_eq box27686_8_gram702_checked box27686_8_gram703_checked

def box27686_8_gram697 : Tree 12 := .split 5 0x857387a3a34140314371 1 7 (-76512878925349) box27686_8_gram698 box27686_8_gram701
private theorem box27686_8_gram697_checked : box27686_8_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram691_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram697_run box27686_8_gram697_left_eq box27686_8_gram697_right_eq box27686_8_gram698_checked box27686_8_gram701_checked

def box27686_8_gram691 : Tree 12 := .split 3 0x61a575a1a941 3 7 (24712096802127) box27686_8_gram692 box27686_8_gram697
private theorem box27686_8_gram691_checked : box27686_8_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram683_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram691_run box27686_8_gram691_left_eq box27686_8_gram691_right_eq box27686_8_gram692_checked box27686_8_gram697_checked

def box27686_8_gram683 : Tree 12 := .split 4 0x9230954143755471 1 10 (135120817922785) box27686_8_gram684 box27686_8_gram691
theorem box27686_8_gram683_checked : box27686_8_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram661_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram683_run box27686_8_gram683_left_eq box27686_8_gram683_right_eq box27686_8_gram684_checked box27686_8_gram691_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
