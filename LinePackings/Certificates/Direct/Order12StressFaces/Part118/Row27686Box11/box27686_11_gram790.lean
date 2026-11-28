module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram789_left.bind (run row27686Orientation.signs 2 0x75a1a941))).map Grid.toRows)
private def box27686_11_gram790_run0 : Option (Grid 12) := box27686_11_gram790_run0Rows.map Grid.ofRows
private theorem box27686_11_gram790_run0_eq : (box27686_11_gram789_left.bind (run row27686Orientation.signs 2 0x75a1a941)) = box27686_11_gram790_run0 := by decide +kernel

private theorem box27686_11_gram790_run : box27686_11_gram789_left.bind (run row27686Orientation.signs 2 0x75a1a941) = box27686_11_gram790_run0 :=
  box27686_11_gram790_run0_eq

private def box27686_11_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram790_run0 0 0 3 7 (25887384663013) false).map Grid.toRows)
private def box27686_11_gram790_left : Option (Grid 12) := box27686_11_gram790_leftRows.map Grid.ofRows
private theorem box27686_11_gram790_left_eq : splitChild? row27686Orientation.signs box27686_11_gram790_run0 0 0 3 7 (25887384663013) false = box27686_11_gram790_left := by decide +kernel

private def box27686_11_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram790_run0 0 0 3 7 (25887384663013) true).map Grid.toRows)
private def box27686_11_gram790_right : Option (Grid 12) := box27686_11_gram790_rightRows.map Grid.ofRows
private theorem box27686_11_gram790_right_eq : splitChild? row27686Orientation.signs box27686_11_gram790_run0 0 0 3 7 (25887384663013) true = box27686_11_gram790_right := by decide +kernel

private theorem box27686_11_gram791_run : box27686_11_gram790_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram790_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram790_left

private def box27686_11_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram790_left 0 0 1 7 (-77798873050952) false).map Grid.toRows)
private def box27686_11_gram791_left : Option (Grid 12) := box27686_11_gram791_leftRows.map Grid.ofRows
private theorem box27686_11_gram791_left_eq : splitChild? row27686Orientation.signs box27686_11_gram790_left 0 0 1 7 (-77798873050952) false = box27686_11_gram791_left := by decide +kernel

private def box27686_11_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram790_left 0 0 1 7 (-77798873050952) true).map Grid.toRows)
private def box27686_11_gram791_right : Option (Grid 12) := box27686_11_gram791_rightRows.map Grid.ofRows
private theorem box27686_11_gram791_right_eq : splitChild? row27686Orientation.signs box27686_11_gram790_left 0 0 1 7 (-77798873050952) true = box27686_11_gram791_right := by decide +kernel

private def box27686_11_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram791_left.bind (run row27686Orientation.signs 32 0xb1626152b281b19852b6b1a5b2659174b2a397839873b57382738173ba3287a1b7818741b398b198b265917497839873b573a273817387a1b7819740b398b19898a3b1938173907384718741b398b79491748493a983978398738173874184a0a94097409140981087a3849352732173a0738073809198715371a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_11_gram792_run0 : Option (Grid 12) := box27686_11_gram792_run0Rows.map Grid.ofRows
private theorem box27686_11_gram792_run0_eq : (box27686_11_gram791_left.bind (run row27686Orientation.signs 32 0xb1626152b281b19852b6b1a5b2659174b2a397839873b57382738173ba3287a1b7818741b398b198b265917497839873b573a273817387a1b7819740b398b19898a3b1938173907384718741b398b79491748493a983978398738173874184a0a94097409140981087a3849352732173a0738073809198715371a34197314031327087a3914375a1a471a37143717031)) = box27686_11_gram792_run0 := by decide +kernel

private def box27686_11_gram792_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram792_run0.bind (run row27686Orientation.signs 32 0xb1626152b281b19852b6b1a5b2659174b2a397839873b57382738173ba3287a1b7818741b398b198b265917497839873b573a273817387a1b7819740b398b19898a3b1938173907384718741b398b794))).map Grid.toRows)
private def box27686_11_gram792_run32 : Option (Grid 12) := box27686_11_gram792_run32Rows.map Grid.ofRows
private theorem box27686_11_gram792_run32_eq : (box27686_11_gram792_run0.bind (run row27686Orientation.signs 32 0xb1626152b281b19852b6b1a5b2659174b2a397839873b57382738173ba3287a1b7818741b398b198b265917497839873b573a273817387a1b7819740b398b19898a3b1938173907384718741b398b794)) = box27686_11_gram792_run32 := by decide +kernel

private def box27686_11_gram792_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram792_run32.bind (run row27686Orientation.signs 8 0xb1626152b281b19852b6b1a5b2659174))).map Grid.toRows)
private def box27686_11_gram792_run64 : Option (Grid 12) := box27686_11_gram792_run64Rows.map Grid.ofRows
private theorem box27686_11_gram792_run64_eq : (box27686_11_gram792_run32.bind (run row27686Orientation.signs 8 0xb1626152b281b19852b6b1a5b2659174)) = box27686_11_gram792_run64 := by decide +kernel

private theorem box27686_11_gram792_run : box27686_11_gram791_left.bind (run row27686Orientation.signs 72 0xb1626152b281b19852b6b1a5b2659174b2a397839873b57382738173ba3287a1b7818741b398b198b265917497839873b573a273817387a1b7819740b398b19898a3b1938173907384718741b398b79491748493a983978398738173874184a0a94097409140981087a3849352732173a0738073809198715371a34197314031327087a3914375a1a471a37143717031) = box27686_11_gram792_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0xb1626152b281b19852b6b1a5b2659174b2a397839873b57382738173ba3287a1b7818741b398b198b265917497839873b573a273817387a1b7819740b398b19898a3b1938173907384718741b398b79491748493a983978398738173874184a0a94097409140981087a3849352732173a0738073809198715371a34197314031327087a3914375a1a471a37143717031 box27686_11_gram792_run0_eq (run_from_eq row27686Orientation.signs 32 8 0xb1626152b281b19852b6b1a5b2659174b2a397839873b57382738173ba3287a1b7818741b398b198b265917497839873b573a273817387a1b7819740b398b19898a3b1938173907384718741b398b794 box27686_11_gram792_run32_eq (box27686_11_gram792_run64_eq))

def box27686_11_gram792 : Tree 12 := .close 72 0xb1626152b281b19852b6b1a5b2659174b2a397839873b57382738173ba3287a1b7818741b398b198b265917497839873b573a273817387a1b7819740b398b19898a3b1938173907384718741b398b79491748493a983978398738173874184a0a94097409140981087a3849352732173a0738073809198715371a34197314031327087a3914375a1a471a37143717031
private theorem box27686_11_gram792_checked : box27686_11_gram792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram791_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram792_run (by decide +kernel)

private def box27686_11_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram791_right.bind (run row27686Orientation.signs 32 0x98b696a5a693956296718621632196b861a592a376a2a62186219840321061a582a3a2738273527381732173847187418041a621321061a581732173a6536352874132108493a9839783a2735273817321738073637284719741a94098409140321087a3849384732173a0738073954398715471a34197314031327087a3914387a175a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_11_gram793_run0 : Option (Grid 12) := box27686_11_gram793_run0Rows.map Grid.ofRows
private theorem box27686_11_gram793_run0_eq : (box27686_11_gram791_right.bind (run row27686Orientation.signs 32 0x98b696a5a693956296718621632196b861a592a376a2a62186219840321061a582a3a2738273527381732173847187418041a621321061a581732173a6536352874132108493a9839783a2735273817321738073637284719741a94098409140321087a3849384732173a0738073954398715471a34197314031327087a3914387a175a1a471a3716371537143717031)) = box27686_11_gram793_run0 := by decide +kernel

private def box27686_11_gram793_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram793_run0.bind (run row27686Orientation.signs 32 0x98b696a5a693956296718621632196b861a592a376a2a62186219840321061a582a3a2738273527381732173847187418041a621321061a581732173a6536352874132108493a9839783a27352738173))).map Grid.toRows)
private def box27686_11_gram793_run32 : Option (Grid 12) := box27686_11_gram793_run32Rows.map Grid.ofRows
private theorem box27686_11_gram793_run32_eq : (box27686_11_gram793_run0.bind (run row27686Orientation.signs 32 0x98b696a5a693956296718621632196b861a592a376a2a62186219840321061a582a3a2738273527381732173847187418041a621321061a581732173a6536352874132108493a9839783a27352738173)) = box27686_11_gram793_run32 := by decide +kernel

private def box27686_11_gram793_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram793_run32.bind (run row27686Orientation.signs 8 0x98b696a5a693956296718621632196b8))).map Grid.toRows)
private def box27686_11_gram793_run64 : Option (Grid 12) := box27686_11_gram793_run64Rows.map Grid.ofRows
private theorem box27686_11_gram793_run64_eq : (box27686_11_gram793_run32.bind (run row27686Orientation.signs 8 0x98b696a5a693956296718621632196b8)) = box27686_11_gram793_run64 := by decide +kernel

private theorem box27686_11_gram793_run : box27686_11_gram791_right.bind (run row27686Orientation.signs 72 0x98b696a5a693956296718621632196b861a592a376a2a62186219840321061a582a3a2738273527381732173847187418041a621321061a581732173a6536352874132108493a9839783a2735273817321738073637284719741a94098409140321087a3849384732173a0738073954398715471a34197314031327087a3914387a175a1a471a3716371537143717031) = box27686_11_gram793_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x98b696a5a693956296718621632196b861a592a376a2a62186219840321061a582a3a2738273527381732173847187418041a621321061a581732173a6536352874132108493a9839783a2735273817321738073637284719741a94098409140321087a3849384732173a0738073954398715471a34197314031327087a3914387a175a1a471a3716371537143717031 box27686_11_gram793_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x98b696a5a693956296718621632196b861a592a376a2a62186219840321061a582a3a2738273527381732173847187418041a621321061a581732173a6536352874132108493a9839783a27352738173 box27686_11_gram793_run32_eq (box27686_11_gram793_run64_eq))

def box27686_11_gram793 : Tree 12 := .close 72 0x98b696a5a693956296718621632196b861a592a376a2a62186219840321061a582a3a2738273527381732173847187418041a621321061a581732173a6536352874132108493a9839783a2735273817321738073637284719741a94098409140321087a3849384732173a0738073954398715471a34197314031327087a3914387a175a1a471a3716371537143717031
private theorem box27686_11_gram793_checked : box27686_11_gram793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram791_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram793_run (by decide +kernel)

def box27686_11_gram791 : Tree 12 := .split 0 0x0 1 7 (-77798873050952) box27686_11_gram792 box27686_11_gram793
private theorem box27686_11_gram791_checked : box27686_11_gram791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram790_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram791_run box27686_11_gram791_left_eq box27686_11_gram791_right_eq box27686_11_gram792_checked box27686_11_gram793_checked

private theorem box27686_11_gram794_run : box27686_11_gram790_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram790_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram790_right

private def box27686_11_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram790_right 0 0 1 7 (-77798873050952) false).map Grid.toRows)
private def box27686_11_gram794_left : Option (Grid 12) := box27686_11_gram794_leftRows.map Grid.ofRows
private theorem box27686_11_gram794_left_eq : splitChild? row27686Orientation.signs box27686_11_gram790_right 0 0 1 7 (-77798873050952) false = box27686_11_gram794_left := by decide +kernel

private def box27686_11_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram790_right 0 0 1 7 (-77798873050952) true).map Grid.toRows)
private def box27686_11_gram794_right : Option (Grid 12) := box27686_11_gram794_rightRows.map Grid.ofRows
private theorem box27686_11_gram794_right_eq : splitChild? row27686Orientation.signs box27686_11_gram790_right 0 0 1 7 (-77798873050952) true = box27686_11_gram794_right := by decide +kernel

private def box27686_11_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram794_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273ba81b7818741a341a490b398b19884a7a08498a3b193a9838173a0738073a09180918741a3419031a490a940b39884a7b7949174879384938193a9839783987397409140981087a35273a07380735371a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_11_gram795_run0 : Option (Grid 12) := box27686_11_gram795_run0Rows.map Grid.ofRows
private theorem box27686_11_gram795_run0_eq : (box27686_11_gram794_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273ba81b7818741a341a490b398b19884a7a08498a3b193a9838173a0738073a09180918741a3419031a490a940b39884a7b7949174879384938193a9839783987397409140981087a35273a07380735371a34197314031327087a3914375a1a471a37143717031)) = box27686_11_gram795_run0 := by decide +kernel

private def box27686_11_gram795_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram795_run0.bind (run row27686Orientation.signs 23 0x52b6b2a3b573a273ba81b7818741a341a490b398b19884a7a08498a3b193a9838173a0738073a09180918741a341))).map Grid.toRows)
private def box27686_11_gram795_run32 : Option (Grid 12) := box27686_11_gram795_run32Rows.map Grid.ofRows
private theorem box27686_11_gram795_run32_eq : (box27686_11_gram795_run0.bind (run row27686Orientation.signs 23 0x52b6b2a3b573a273ba81b7818741a341a490b398b19884a7a08498a3b193a9838173a0738073a09180918741a341)) = box27686_11_gram795_run32 := by decide +kernel

private theorem box27686_11_gram795_run : box27686_11_gram794_left.bind (run row27686Orientation.signs 55 0x52b6b2a3b573a273ba81b7818741a341a490b398b19884a7a08498a3b193a9838173a0738073a09180918741a3419031a490a940b39884a7b7949174879384938193a9839783987397409140981087a35273a07380735371a34197314031327087a3914375a1a471a37143717031) = box27686_11_gram795_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x52b6b2a3b573a273ba81b7818741a341a490b398b19884a7a08498a3b193a9838173a0738073a09180918741a3419031a490a940b39884a7b7949174879384938193a9839783987397409140981087a35273a07380735371a34197314031327087a3914375a1a471a37143717031 box27686_11_gram795_run0_eq (box27686_11_gram795_run32_eq)

def box27686_11_gram795 : Tree 12 := .close 55 0x52b6b2a3b573a273ba81b7818741a341a490b398b19884a7a08498a3b193a9838173a0738073a09180918741a3419031a490a940b39884a7b7949174879384938193a9839783987397409140981087a35273a07380735371a34197314031327087a3914375a1a471a37143717031
private theorem box27686_11_gram795_checked : box27686_11_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram794_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram795_run (by decide +kernel)

private def box27686_11_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram794_right.bind (run row27686Orientation.signs 32 0xb398b198b7949174b1939783817387a19840b398917497838173807387a1847187419031984091408173807387a18471874191749783817387a18741817387a18741817387a1817387a18173874181738741849381738471874184a0981087a384932173a07380739871a34197314031327087a39143a471a371537143717031))).map Grid.toRows)
private def box27686_11_gram796_run0 : Option (Grid 12) := box27686_11_gram796_run0Rows.map Grid.ofRows
private theorem box27686_11_gram796_run0_eq : (box27686_11_gram794_right.bind (run row27686Orientation.signs 32 0xb398b198b7949174b1939783817387a19840b398917497838173807387a1847187419031984091408173807387a18471874191749783817387a18741817387a18741817387a1817387a18173874181738741849381738471874184a0981087a384932173a07380739871a34197314031327087a39143a471a371537143717031)) = box27686_11_gram796_run0 := by decide +kernel

private def box27686_11_gram796_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram796_run0.bind (run row27686Orientation.signs 32 0xb398b198b7949174b1939783817387a19840b398917497838173807387a1847187419031984091408173807387a18471874191749783817387a18741817387a1))).map Grid.toRows)
private def box27686_11_gram796_run32 : Option (Grid 12) := box27686_11_gram796_run32Rows.map Grid.ofRows
private theorem box27686_11_gram796_run32_eq : (box27686_11_gram796_run0.bind (run row27686Orientation.signs 32 0xb398b198b7949174b1939783817387a19840b398917497838173807387a1847187419031984091408173807387a18471874191749783817387a18741817387a1)) = box27686_11_gram796_run32 := by decide +kernel

private theorem box27686_11_gram796_run : box27686_11_gram794_right.bind (run row27686Orientation.signs 64 0xb398b198b7949174b1939783817387a19840b398917497838173807387a1847187419031984091408173807387a18471874191749783817387a18741817387a18741817387a1817387a18173874181738741849381738471874184a0981087a384932173a07380739871a34197314031327087a39143a471a371537143717031) = box27686_11_gram796_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0xb398b198b7949174b1939783817387a19840b398917497838173807387a1847187419031984091408173807387a18471874191749783817387a18741817387a18741817387a1817387a18173874181738741849381738471874184a0981087a384932173a07380739871a34197314031327087a39143a471a371537143717031 box27686_11_gram796_run0_eq (box27686_11_gram796_run32_eq)

private def box27686_11_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram796_run32 0 0 1 10 (124419100516100) false).map Grid.toRows)
private def box27686_11_gram796_left : Option (Grid 12) := box27686_11_gram796_leftRows.map Grid.ofRows
private theorem box27686_11_gram796_left_eq : splitChild? row27686Orientation.signs box27686_11_gram796_run32 0 0 1 10 (124419100516100) false = box27686_11_gram796_left := by decide +kernel

private def box27686_11_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram796_run32 0 0 1 10 (124419100516100) true).map Grid.toRows)
private def box27686_11_gram796_right : Option (Grid 12) := box27686_11_gram796_rightRows.map Grid.ofRows
private theorem box27686_11_gram796_right_eq : splitChild? row27686Orientation.signs box27686_11_gram796_run32 0 0 1 10 (124419100516100) true = box27686_11_gram796_right := by decide +kernel

private def box27686_11_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram796_left.bind (run row27686Orientation.signs 32 0xb1626152b2a1ba81ba2181909810b19880a752b6b26590a4a0947094b184917498a3b2a3a9839783b573a27352738173a073807387a175a184a1ba81b781a471a3718741a341a940))).map Grid.toRows)
private def box27686_11_gram797_run0 : Option (Grid 12) := box27686_11_gram797_run0Rows.map Grid.ofRows
private theorem box27686_11_gram797_run0_eq : (box27686_11_gram796_left.bind (run row27686Orientation.signs 32 0xb1626152b2a1ba81ba2181909810b19880a752b6b26590a4a0947094b184917498a3b2a3a9839783b573a27352738173a073807387a175a184a1ba81b781a471a3718741a341a940)) = box27686_11_gram797_run0 := by decide +kernel

private def box27686_11_gram797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram797_run0.bind (run row27686Orientation.signs 4 0xb1626152b2a1ba81))).map Grid.toRows)
private def box27686_11_gram797_run32 : Option (Grid 12) := box27686_11_gram797_run32Rows.map Grid.ofRows
private theorem box27686_11_gram797_run32_eq : (box27686_11_gram797_run0.bind (run row27686Orientation.signs 4 0xb1626152b2a1ba81)) = box27686_11_gram797_run32 := by decide +kernel

private theorem box27686_11_gram797_run : box27686_11_gram796_left.bind (run row27686Orientation.signs 36 0xb1626152b2a1ba81ba2181909810b19880a752b6b26590a4a0947094b184917498a3b2a3a9839783b573a27352738173a073807387a175a184a1ba81b781a471a3718741a341a940) = box27686_11_gram797_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb1626152b2a1ba81ba2181909810b19880a752b6b26590a4a0947094b184917498a3b2a3a9839783b573a27352738173a073807387a175a184a1ba81b781a471a3718741a341a940 box27686_11_gram797_run0_eq (box27686_11_gram797_run32_eq)

def box27686_11_gram797 : Tree 12 := .close 36 0xb1626152b2a1ba81ba2181909810b19880a752b6b26590a4a0947094b184917498a3b2a3a9839783b573a27352738173a073807387a175a184a1ba81b781a471a3718741a341a940
private theorem box27686_11_gram797_checked : box27686_11_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram796_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram797_run (by decide +kernel)

private def box27686_11_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram796_right.bind (run row27686Orientation.signs 9 0x52b6b2a3b573a273527375a1ba81b781a341))).map Grid.toRows)
private def box27686_11_gram798_run0 : Option (Grid 12) := box27686_11_gram798_run0Rows.map Grid.ofRows
private theorem box27686_11_gram798_run0_eq : (box27686_11_gram796_right.bind (run row27686Orientation.signs 9 0x52b6b2a3b573a273527375a1ba81b781a341)) = box27686_11_gram798_run0 := by decide +kernel

private theorem box27686_11_gram798_run : box27686_11_gram796_right.bind (run row27686Orientation.signs 9 0x52b6b2a3b573a273527375a1ba81b781a341) = box27686_11_gram798_run0 :=
  box27686_11_gram798_run0_eq

def box27686_11_gram798 : Tree 12 := .close 9 0x52b6b2a3b573a273527375a1ba81b781a341
private theorem box27686_11_gram798_checked : box27686_11_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram796_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram798_run (by decide +kernel)

def box27686_11_gram796 : Tree 12 := .split 64 0xb398b198b7949174b1939783817387a19840b398917497838173807387a1847187419031984091408173807387a18471874191749783817387a18741817387a18741817387a1817387a18173874181738741849381738471874184a0981087a384932173a07380739871a34197314031327087a39143a471a371537143717031 1 10 (124419100516100) box27686_11_gram797 box27686_11_gram798
private theorem box27686_11_gram796_checked : box27686_11_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram794_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram796_run box27686_11_gram796_left_eq box27686_11_gram796_right_eq box27686_11_gram797_checked box27686_11_gram798_checked

def box27686_11_gram794 : Tree 12 := .split 0 0x0 1 7 (-77798873050952) box27686_11_gram795 box27686_11_gram796
private theorem box27686_11_gram794_checked : box27686_11_gram794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram790_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram794_run box27686_11_gram794_left_eq box27686_11_gram794_right_eq box27686_11_gram795_checked box27686_11_gram796_checked

def box27686_11_gram790 : Tree 12 := .split 2 0x75a1a941 3 7 (25887384663013) box27686_11_gram791 box27686_11_gram794
theorem box27686_11_gram790_checked : box27686_11_gram790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram789_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram790_run box27686_11_gram790_left_eq box27686_11_gram790_right_eq box27686_11_gram791_checked box27686_11_gram794_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
