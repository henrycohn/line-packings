module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_9_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram689_right.bind (run row27686Orientation.signs 5 0x92309541437575a15471))).map Grid.toRows)
private def box27686_9_gram711_run0 : Option (Grid 12) := box27686_9_gram711_run0Rows.map Grid.ofRows
private theorem box27686_9_gram711_run0_eq : (box27686_9_gram689_right.bind (run row27686Orientation.signs 5 0x92309541437575a15471)) = box27686_9_gram711_run0 := by decide +kernel

private theorem box27686_9_gram711_run : box27686_9_gram689_right.bind (run row27686Orientation.signs 5 0x92309541437575a15471) = box27686_9_gram711_run0 :=
  box27686_9_gram711_run0_eq

private def box27686_9_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram711_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram711_left : Option (Grid 12) := box27686_9_gram711_leftRows.map Grid.ofRows
private theorem box27686_9_gram711_left_eq : splitChild? row27686Orientation.signs box27686_9_gram711_run0 0 0 1 10 (135438415910916) false = box27686_9_gram711_left := by decide +kernel

private def box27686_9_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram711_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram711_right : Option (Grid 12) := box27686_9_gram711_rightRows.map Grid.ofRows
private theorem box27686_9_gram711_right_eq : splitChild? row27686Orientation.signs box27686_9_gram711_run0 0 0 1 10 (135438415910916) true = box27686_9_gram711_right := by decide +kernel

private def box27686_9_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram711_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_9_gram712_run0 : Option (Grid 12) := box27686_9_gram712_run0Rows.map Grid.ofRows
private theorem box27686_9_gram712_run0_eq : (box27686_9_gram711_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_9_gram712_run0 := by decide +kernel

private theorem box27686_9_gram712_run : box27686_9_gram711_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_9_gram712_run0 :=
  box27686_9_gram712_run0_eq

private def box27686_9_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram712_run0 0 0 3 7 (25102864344801) false).map Grid.toRows)
private def box27686_9_gram712_left : Option (Grid 12) := box27686_9_gram712_leftRows.map Grid.ofRows
private theorem box27686_9_gram712_left_eq : splitChild? row27686Orientation.signs box27686_9_gram712_run0 0 0 3 7 (25102864344801) false = box27686_9_gram712_left := by decide +kernel

private def box27686_9_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram712_run0 0 0 3 7 (25102864344801) true).map Grid.toRows)
private def box27686_9_gram712_right : Option (Grid 12) := box27686_9_gram712_rightRows.map Grid.ofRows
private theorem box27686_9_gram712_right_eq : splitChild? row27686Orientation.signs box27686_9_gram712_run0 0 0 3 7 (25102864344801) true = box27686_9_gram712_right := by decide +kernel

private theorem box27686_9_gram713_run : box27686_9_gram712_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram712_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram712_left

private def box27686_9_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram712_left 0 0 1 7 (-76941210275702) false).map Grid.toRows)
private def box27686_9_gram713_left : Option (Grid 12) := box27686_9_gram713_leftRows.map Grid.ofRows
private theorem box27686_9_gram713_left_eq : splitChild? row27686Orientation.signs box27686_9_gram712_left 0 0 1 7 (-76941210275702) false = box27686_9_gram713_left := by decide +kernel

private def box27686_9_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram712_left 0 0 1 7 (-76941210275702) true).map Grid.toRows)
private def box27686_9_gram713_right : Option (Grid 12) := box27686_9_gram713_rightRows.map Grid.ofRows
private theorem box27686_9_gram713_right_eq : splitChild? row27686Orientation.signs box27686_9_gram712_left 0 0 1 7 (-76941210275702) true = box27686_9_gram713_right := by decide +kernel

private def box27686_9_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram713_left.bind (run row27686Orientation.signs 32 0xb1626152b281b2a8b19852b6b1a5b2659174b2a39783b573a2738273817387a1ba81b781b398b198b794917498a3b19381738741a341a490b3988493a9839783987381738471874184a0a940974087a38493a98352732173a073807398715371a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_9_gram714_run0 : Option (Grid 12) := box27686_9_gram714_run0Rows.map Grid.ofRows
private theorem box27686_9_gram714_run0_eq : (box27686_9_gram713_left.bind (run row27686Orientation.signs 32 0xb1626152b281b2a8b19852b6b1a5b2659174b2a39783b573a2738273817387a1ba81b781b398b198b794917498a3b19381738741a341a490b3988493a9839783987381738471874184a0a940974087a38493a98352732173a073807398715371a34197314031327087a3914375a1a471a37143717031)) = box27686_9_gram714_run0 := by decide +kernel

private def box27686_9_gram714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram714_run0.bind (run row27686Orientation.signs 27 0xb1626152b281b2a8b19852b6b1a5b2659174b2a39783b573a2738273817387a1ba81b781b398b198b794917498a3b19381738741a341))).map Grid.toRows)
private def box27686_9_gram714_run32 : Option (Grid 12) := box27686_9_gram714_run32Rows.map Grid.ofRows
private theorem box27686_9_gram714_run32_eq : (box27686_9_gram714_run0.bind (run row27686Orientation.signs 27 0xb1626152b281b2a8b19852b6b1a5b2659174b2a39783b573a2738273817387a1ba81b781b398b198b794917498a3b19381738741a341)) = box27686_9_gram714_run32 := by decide +kernel

private theorem box27686_9_gram714_run : box27686_9_gram713_left.bind (run row27686Orientation.signs 59 0xb1626152b281b2a8b19852b6b1a5b2659174b2a39783b573a2738273817387a1ba81b781b398b198b794917498a3b19381738741a341a490b3988493a9839783987381738471874184a0a940974087a38493a98352732173a073807398715371a34197314031327087a3914375a1a471a37143717031) = box27686_9_gram714_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xb1626152b281b2a8b19852b6b1a5b2659174b2a39783b573a2738273817387a1ba81b781b398b198b794917498a3b19381738741a341a490b3988493a9839783987381738471874184a0a940974087a38493a98352732173a073807398715371a34197314031327087a3914375a1a471a37143717031 box27686_9_gram714_run0_eq (box27686_9_gram714_run32_eq)

def box27686_9_gram714 : Tree 12 := .close 59 0xb1626152b281b2a8b19852b6b1a5b2659174b2a39783b573a2738273817387a1ba81b781b398b198b794917498a3b19381738741a341a490b3988493a9839783987381738471874184a0a940974087a38493a98352732173a073807398715371a34197314031327087a3914375a1a471a37143717031
private theorem box27686_9_gram714_checked : box27686_9_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram713_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram714_run (by decide +kernel)

private def box27686_9_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram713_right.bind (run row27686Orientation.signs 32 0x9762769196719761762196b861a52173769296a19741a62186219140321096b861a592a3a2738273817321738741a6218621a9409840321061a58493a9839783a27382732173a65363528471981032108473527381732173a073807363724031327087a3914387a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_9_gram715_run0 : Option (Grid 12) := box27686_9_gram715_run0Rows.map Grid.ofRows
private theorem box27686_9_gram715_run0_eq : (box27686_9_gram713_right.bind (run row27686Orientation.signs 32 0x9762769196719761762196b861a52173769296a19741a62186219140321096b861a592a3a2738273817321738741a6218621a9409840321061a58493a9839783a27382732173a65363528471981032108473527381732173a073807363724031327087a3914387a175a1a471a371537143717031)) = box27686_9_gram715_run0 := by decide +kernel

private def box27686_9_gram715_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram715_run0.bind (run row27686Orientation.signs 26 0x9762769196719761762196b861a52173769296a19741a62186219140321096b861a592a3a2738273817321738741a6218621a940))).map Grid.toRows)
private def box27686_9_gram715_run32 : Option (Grid 12) := box27686_9_gram715_run32Rows.map Grid.ofRows
private theorem box27686_9_gram715_run32_eq : (box27686_9_gram715_run0.bind (run row27686Orientation.signs 26 0x9762769196719761762196b861a52173769296a19741a62186219140321096b861a592a3a2738273817321738741a6218621a940)) = box27686_9_gram715_run32 := by decide +kernel

private theorem box27686_9_gram715_run : box27686_9_gram713_right.bind (run row27686Orientation.signs 58 0x9762769196719761762196b861a52173769296a19741a62186219140321096b861a592a3a2738273817321738741a6218621a9409840321061a58493a9839783a27382732173a65363528471981032108473527381732173a073807363724031327087a3914387a175a1a471a371537143717031) = box27686_9_gram715_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x9762769196719761762196b861a52173769296a19741a62186219140321096b861a592a3a2738273817321738741a6218621a9409840321061a58493a9839783a27382732173a65363528471981032108473527381732173a073807363724031327087a3914387a175a1a471a371537143717031 box27686_9_gram715_run0_eq (box27686_9_gram715_run32_eq)

def box27686_9_gram715 : Tree 12 := .close 58 0x9762769196719761762196b861a52173769296a19741a62186219140321096b861a592a3a2738273817321738741a6218621a9409840321061a58493a9839783a27382732173a65363528471981032108473527381732173a073807363724031327087a3914387a175a1a471a371537143717031
private theorem box27686_9_gram715_checked : box27686_9_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram713_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram715_run (by decide +kernel)

def box27686_9_gram713 : Tree 12 := .split 0 0x0 1 7 (-76941210275702) box27686_9_gram714 box27686_9_gram715
private theorem box27686_9_gram713_checked : box27686_9_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram712_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram713_run box27686_9_gram713_left_eq box27686_9_gram713_right_eq box27686_9_gram714_checked box27686_9_gram715_checked

private def box27686_9_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram712_right.bind (run row27686Orientation.signs 4 0x9140a34140314371))).map Grid.toRows)
private def box27686_9_gram716_run0 : Option (Grid 12) := box27686_9_gram716_run0Rows.map Grid.ofRows
private theorem box27686_9_gram716_run0_eq : (box27686_9_gram712_right.bind (run row27686Orientation.signs 4 0x9140a34140314371)) = box27686_9_gram716_run0 := by decide +kernel

private theorem box27686_9_gram716_run : box27686_9_gram712_right.bind (run row27686Orientation.signs 4 0x9140a34140314371) = box27686_9_gram716_run0 :=
  box27686_9_gram716_run0_eq

private def box27686_9_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram716_run0 0 0 1 7 (-76941210275702) false).map Grid.toRows)
private def box27686_9_gram716_left : Option (Grid 12) := box27686_9_gram716_leftRows.map Grid.ofRows
private theorem box27686_9_gram716_left_eq : splitChild? row27686Orientation.signs box27686_9_gram716_run0 0 0 1 7 (-76941210275702) false = box27686_9_gram716_left := by decide +kernel

private def box27686_9_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram716_run0 0 0 1 7 (-76941210275702) true).map Grid.toRows)
private def box27686_9_gram716_right : Option (Grid 12) := box27686_9_gram716_rightRows.map Grid.ofRows
private theorem box27686_9_gram716_right_eq : splitChild? row27686Orientation.signs box27686_9_gram716_run0 0 0 1 7 (-76941210275702) true = box27686_9_gram716_right := by decide +kernel

private def box27686_9_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram716_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b792a34192a0a490a9409740b398b794a094a08498a38493a983a08398738091a3419031a490a940974091409174a9839783a273a07380739871a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_9_gram717_run0 : Option (Grid 12) := box27686_9_gram717_run0Rows.map Grid.ofRows
private theorem box27686_9_gram717_run0_eq : (box27686_9_gram716_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b792a34192a0a490a9409740b398b794a094a08498a38493a983a08398738091a3419031a490a940974091409174a9839783a273a07380739871a34197314031327087a3914375a1a471a37143717031)) = box27686_9_gram717_run0 := by decide +kernel

private def box27686_9_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram717_run0.bind (run row27686Orientation.signs 13 0x52b6b2a3b573a2735273b792a34192a0a490a9409740b398b794))).map Grid.toRows)
private def box27686_9_gram717_run32 : Option (Grid 12) := box27686_9_gram717_run32Rows.map Grid.ofRows
private theorem box27686_9_gram717_run32_eq : (box27686_9_gram717_run0.bind (run row27686Orientation.signs 13 0x52b6b2a3b573a2735273b792a34192a0a490a9409740b398b794)) = box27686_9_gram717_run32 := by decide +kernel

private theorem box27686_9_gram717_run : box27686_9_gram716_left.bind (run row27686Orientation.signs 45 0x52b6b2a3b573a2735273b792a34192a0a490a9409740b398b794a094a08498a38493a983a08398738091a3419031a490a940974091409174a9839783a273a07380739871a34197314031327087a3914375a1a471a37143717031) = box27686_9_gram717_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52b6b2a3b573a2735273b792a34192a0a490a9409740b398b794a094a08498a38493a983a08398738091a3419031a490a940974091409174a9839783a273a07380739871a34197314031327087a3914375a1a471a37143717031 box27686_9_gram717_run0_eq (box27686_9_gram717_run32_eq)

def box27686_9_gram717 : Tree 12 := .close 45 0x52b6b2a3b573a2735273b792a34192a0a490a9409740b398b794a094a08498a38493a983a08398738091a3419031a490a940974091409174a9839783a273a07380739871a34197314031327087a3914375a1a471a37143717031
private theorem box27686_9_gram717_checked : box27686_9_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram716_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram717_run (by decide +kernel)

private def box27686_9_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram716_right.bind (run row27686Orientation.signs 32 0xb273b763b7537653b792b562b35263527532973163b996b8b2a852b6b2659174b2a392a39783b573827387a1ba81b781b398b198b7949174b19397839173817387a18621a9409840b3989174978382738173807387a18471874181738741984084938173807361528471874184a0981087a38493a983a27352732173a073807363729871a34197314031327087a3914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_9_gram718_run0 : Option (Grid 12) := box27686_9_gram718_run0Rows.map Grid.ofRows
private theorem box27686_9_gram718_run0_eq : (box27686_9_gram716_right.bind (run row27686Orientation.signs 32 0xb273b763b7537653b792b562b35263527532973163b996b8b2a852b6b2659174b2a392a39783b573827387a1ba81b781b398b198b7949174b19397839173817387a18621a9409840b3989174978382738173807387a18471874181738741984084938173807361528471874184a0981087a38493a983a27352732173a073807363729871a34197314031327087a3914375a1a471a371537143717031)) = box27686_9_gram718_run0 := by decide +kernel

private def box27686_9_gram718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram718_run0.bind (run row27686Orientation.signs 32 0xb273b763b7537653b792b562b35263527532973163b996b8b2a852b6b2659174b2a392a39783b573827387a1ba81b781b398b198b7949174b19397839173817387a18621a9409840b3989174978382738173807387a1847187418173))).map Grid.toRows)
private def box27686_9_gram718_run32 : Option (Grid 12) := box27686_9_gram718_run32Rows.map Grid.ofRows
private theorem box27686_9_gram718_run32_eq : (box27686_9_gram718_run0.bind (run row27686Orientation.signs 32 0xb273b763b7537653b792b562b35263527532973163b996b8b2a852b6b2659174b2a392a39783b573827387a1ba81b781b398b198b7949174b19397839173817387a18621a9409840b3989174978382738173807387a1847187418173)) = box27686_9_gram718_run32 := by decide +kernel

private def box27686_9_gram718_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram718_run32.bind (run row27686Orientation.signs 14 0xb273b763b7537653b792b562b35263527532973163b996b8b2a852b6))).map Grid.toRows)
private def box27686_9_gram718_run64 : Option (Grid 12) := box27686_9_gram718_run64Rows.map Grid.ofRows
private theorem box27686_9_gram718_run64_eq : (box27686_9_gram718_run32.bind (run row27686Orientation.signs 14 0xb273b763b7537653b792b562b35263527532973163b996b8b2a852b6)) = box27686_9_gram718_run64 := by decide +kernel

private theorem box27686_9_gram718_run : box27686_9_gram716_right.bind (run row27686Orientation.signs 78 0xb273b763b7537653b792b562b35263527532973163b996b8b2a852b6b2659174b2a392a39783b573827387a1ba81b781b398b198b7949174b19397839173817387a18621a9409840b3989174978382738173807387a18471874181738741984084938173807361528471874184a0981087a38493a983a27352732173a073807363729871a34197314031327087a3914375a1a471a371537143717031) = box27686_9_gram718_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0xb273b763b7537653b792b562b35263527532973163b996b8b2a852b6b2659174b2a392a39783b573827387a1ba81b781b398b198b7949174b19397839173817387a18621a9409840b3989174978382738173807387a18471874181738741984084938173807361528471874184a0981087a38493a983a27352732173a073807363729871a34197314031327087a3914375a1a471a371537143717031 box27686_9_gram718_run0_eq (run_from_eq row27686Orientation.signs 32 14 0xb273b763b7537653b792b562b35263527532973163b996b8b2a852b6b2659174b2a392a39783b573827387a1ba81b781b398b198b7949174b19397839173817387a18621a9409840b3989174978382738173807387a1847187418173 box27686_9_gram718_run32_eq (box27686_9_gram718_run64_eq))

def box27686_9_gram718 : Tree 12 := .close 78 0xb273b763b7537653b792b562b35263527532973163b996b8b2a852b6b2659174b2a392a39783b573827387a1ba81b781b398b198b7949174b19397839173817387a18621a9409840b3989174978382738173807387a18471874181738741984084938173807361528471874184a0981087a38493a983a27352732173a073807363729871a34197314031327087a3914375a1a471a371537143717031
private theorem box27686_9_gram718_checked : box27686_9_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram716_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram718_run (by decide +kernel)

def box27686_9_gram716 : Tree 12 := .split 4 0x9140a34140314371 1 7 (-76941210275702) box27686_9_gram717 box27686_9_gram718
private theorem box27686_9_gram716_checked : box27686_9_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram712_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram716_run box27686_9_gram716_left_eq box27686_9_gram716_right_eq box27686_9_gram717_checked box27686_9_gram718_checked

def box27686_9_gram712 : Tree 12 := .split 2 0x75a1a471 3 7 (25102864344801) box27686_9_gram713 box27686_9_gram716
private theorem box27686_9_gram712_checked : box27686_9_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram711_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram712_run box27686_9_gram712_left_eq box27686_9_gram712_right_eq box27686_9_gram713_checked box27686_9_gram716_checked

private def box27686_9_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram711_right.bind (run row27686Orientation.signs 2 0xa471a941))).map Grid.toRows)
private def box27686_9_gram719_run0 : Option (Grid 12) := box27686_9_gram719_run0Rows.map Grid.ofRows
private theorem box27686_9_gram719_run0_eq : (box27686_9_gram711_right.bind (run row27686Orientation.signs 2 0xa471a941)) = box27686_9_gram719_run0 := by decide +kernel

private theorem box27686_9_gram719_run : box27686_9_gram711_right.bind (run row27686Orientation.signs 2 0xa471a941) = box27686_9_gram719_run0 :=
  box27686_9_gram719_run0_eq

private def box27686_9_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram719_run0 0 0 3 7 (25102864344801) false).map Grid.toRows)
private def box27686_9_gram719_left : Option (Grid 12) := box27686_9_gram719_leftRows.map Grid.ofRows
private theorem box27686_9_gram719_left_eq : splitChild? row27686Orientation.signs box27686_9_gram719_run0 0 0 3 7 (25102864344801) false = box27686_9_gram719_left := by decide +kernel

private def box27686_9_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram719_run0 0 0 3 7 (25102864344801) true).map Grid.toRows)
private def box27686_9_gram719_right : Option (Grid 12) := box27686_9_gram719_rightRows.map Grid.ofRows
private theorem box27686_9_gram719_right_eq : splitChild? row27686Orientation.signs box27686_9_gram719_run0 0 0 3 7 (25102864344801) true = box27686_9_gram719_right := by decide +kernel

private theorem box27686_9_gram720_run : box27686_9_gram719_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram719_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram719_left

private def box27686_9_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram719_left 0 0 1 7 (-76941210275702) false).map Grid.toRows)
private def box27686_9_gram720_left : Option (Grid 12) := box27686_9_gram720_leftRows.map Grid.ofRows
private theorem box27686_9_gram720_left_eq : splitChild? row27686Orientation.signs box27686_9_gram719_left 0 0 1 7 (-76941210275702) false = box27686_9_gram720_left := by decide +kernel

private def box27686_9_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram719_left 0 0 1 7 (-76941210275702) true).map Grid.toRows)
private def box27686_9_gram720_right : Option (Grid 12) := box27686_9_gram720_rightRows.map Grid.ofRows
private theorem box27686_9_gram720_right_eq : splitChild? row27686Orientation.signs box27686_9_gram719_left 0 0 1 7 (-76941210275702) true = box27686_9_gram720_right := by decide +kernel

private def box27686_9_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram720_left.bind (run row27686Orientation.signs 25 0x615280919871a9409740914087a3a27352732173a073507363725371a3419731503140313270914375a1a471537143717031))).map Grid.toRows)
private def box27686_9_gram721_run0 : Option (Grid 12) := box27686_9_gram721_run0Rows.map Grid.ofRows
private theorem box27686_9_gram721_run0_eq : (box27686_9_gram720_left.bind (run row27686Orientation.signs 25 0x615280919871a9409740914087a3a27352732173a073507363725371a3419731503140313270914375a1a471537143717031)) = box27686_9_gram721_run0 := by decide +kernel

private theorem box27686_9_gram721_run : box27686_9_gram720_left.bind (run row27686Orientation.signs 25 0x615280919871a9409740914087a3a27352732173a073507363725371a3419731503140313270914375a1a471537143717031) = box27686_9_gram721_run0 :=
  box27686_9_gram721_run0_eq

private def box27686_9_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram721_run0 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram721_left : Option (Grid 12) := box27686_9_gram721_leftRows.map Grid.ofRows
private theorem box27686_9_gram721_left_eq : splitChild? row27686Orientation.signs box27686_9_gram721_run0 0 0 1 10 (147137857037959) false = box27686_9_gram721_left := by decide +kernel

private def box27686_9_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram721_run0 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram721_right : Option (Grid 12) := box27686_9_gram721_rightRows.map Grid.ofRows
private theorem box27686_9_gram721_right_eq : splitChild? row27686Orientation.signs box27686_9_gram721_run0 0 0 1 10 (147137857037959) true = box27686_9_gram721_right := by decide +kernel

private def box27686_9_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram721_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a5957396719571a6218621a94061a5917482a390a3a98397839873a27382738173a073769296725371a341a62192a0a9409840974084a761a597a387a392a390a380a3a983a273a07387a175a1a471a371a051a341a621))).map Grid.toRows)
private def box27686_9_gram722_run0 : Option (Grid 12) := box27686_9_gram722_run0Rows.map Grid.ofRows
private theorem box27686_9_gram722_run0_eq : (box27686_9_gram721_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a5957396719571a6218621a94061a5917482a390a3a98397839873a27382738173a073769296725371a341a62192a0a9409840974084a761a597a387a392a390a380a3a983a273a07387a175a1a471a371a051a341a621)) = box27686_9_gram722_run0 := by decide +kernel

private def box27686_9_gram722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram722_run0.bind (run row27686Orientation.signs 15 0x86b996b898b696a5957396719571a6218621a94061a5917482a390a3a983))).map Grid.toRows)
private def box27686_9_gram722_run32 : Option (Grid 12) := box27686_9_gram722_run32Rows.map Grid.ofRows
private theorem box27686_9_gram722_run32_eq : (box27686_9_gram722_run0.bind (run row27686Orientation.signs 15 0x86b996b898b696a5957396719571a6218621a94061a5917482a390a3a983)) = box27686_9_gram722_run32 := by decide +kernel

private theorem box27686_9_gram722_run : box27686_9_gram721_left.bind (run row27686Orientation.signs 47 0x86b996b898b696a5957396719571a6218621a94061a5917482a390a3a98397839873a27382738173a073769296725371a341a62192a0a9409840974084a761a597a387a392a390a380a3a983a273a07387a175a1a471a371a051a341a621) = box27686_9_gram722_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x86b996b898b696a5957396719571a6218621a94061a5917482a390a3a98397839873a27382738173a073769296725371a341a62192a0a9409840974084a761a597a387a392a390a380a3a983a273a07387a175a1a471a371a051a341a621 box27686_9_gram722_run0_eq (box27686_9_gram722_run32_eq)

def box27686_9_gram722 : Tree 12 := .close 47 0x86b996b898b696a5957396719571a6218621a94061a5917482a390a3a98397839873a27382738173a073769296725371a341a62192a0a9409840974084a761a597a387a392a390a380a3a983a273a07387a175a1a471a371a051a341a621
private theorem box27686_9_gram722_checked : box27686_9_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram721_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram722_run (by decide +kernel)

private def box27686_9_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram721_right.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974061a590a38273217376a2a0515031a62132a0a940984061a587a38493a2732173a073a653635284715371a34132a084a7a67587a3a2735273a073807375a182a1a471a051a341))).map Grid.toRows)
private def box27686_9_gram723_run0 : Option (Grid 12) := box27686_9_gram723_run0Rows.map Grid.ofRows
private theorem box27686_9_gram723_run0_eq : (box27686_9_gram721_right.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974061a590a38273217376a2a0515031a62132a0a940984061a587a38493a2732173a073a653635284715371a34132a084a7a67587a3a2735273a073807375a182a1a471a051a341)) = box27686_9_gram723_run0 := by decide +kernel

private def box27686_9_gram723_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram723_run0.bind (run row27686Orientation.signs 11 0x86b996b898b69873967186217621974061a590a38273))).map Grid.toRows)
private def box27686_9_gram723_run32 : Option (Grid 12) := box27686_9_gram723_run32Rows.map Grid.ofRows
private theorem box27686_9_gram723_run32_eq : (box27686_9_gram723_run0.bind (run row27686Orientation.signs 11 0x86b996b898b69873967186217621974061a590a38273)) = box27686_9_gram723_run32 := by decide +kernel

private theorem box27686_9_gram723_run : box27686_9_gram721_right.bind (run row27686Orientation.signs 43 0x86b996b898b69873967186217621974061a590a38273217376a2a0515031a62132a0a940984061a587a38493a2732173a073a653635284715371a34132a084a7a67587a3a2735273a073807375a182a1a471a051a341) = box27686_9_gram723_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x86b996b898b69873967186217621974061a590a38273217376a2a0515031a62132a0a940984061a587a38493a2732173a073a653635284715371a34132a084a7a67587a3a2735273a073807375a182a1a471a051a341 box27686_9_gram723_run0_eq (box27686_9_gram723_run32_eq)

def box27686_9_gram723 : Tree 12 := .close 43 0x86b996b898b69873967186217621974061a590a38273217376a2a0515031a62132a0a940984061a587a38493a2732173a073a653635284715371a34132a084a7a67587a3a2735273a073807375a182a1a471a051a341
private theorem box27686_9_gram723_checked : box27686_9_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram721_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram723_run (by decide +kernel)

def box27686_9_gram721 : Tree 12 := .split 25 0x615280919871a9409740914087a3a27352732173a073507363725371a3419731503140313270914375a1a471537143717031 1 10 (147137857037959) box27686_9_gram722 box27686_9_gram723
private theorem box27686_9_gram721_checked : box27686_9_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram720_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram721_run box27686_9_gram721_left_eq box27686_9_gram721_right_eq box27686_9_gram722_checked box27686_9_gram723_checked

private def box27686_9_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram720_right.bind (run row27686Orientation.signs 32 0x7691967197619741763163b996b8b39898b697837632862198409140321086b963b9b39884a798b690a38493a983873280919671826186217621984086b984a798b661a521738732809196718261a621862176219840321086b998b661a5a27382732173809196718261a621862176219840321086b998b661a5a27382732173809196718261a62186217621a940321098b661a5a2738273217396718261a051a62186217621321061a5a27382732173a621321061a5a2732173507376a2a6219840321061a5849321738073a65363529741973198409140321084a787a38493a2735273217380739853954363728571a34150314031327087a3914387a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_9_gram724_run0 : Option (Grid 12) := box27686_9_gram724_run0Rows.map Grid.ofRows
private theorem box27686_9_gram724_run0_eq : (box27686_9_gram720_right.bind (run row27686Orientation.signs 32 0x7691967197619741763163b996b8b39898b697837632862198409140321086b963b9b39884a798b690a38493a983873280919671826186217621984086b984a798b661a521738732809196718261a621862176219840321086b998b661a5a27382732173809196718261a621862176219840321086b998b661a5a27382732173809196718261a62186217621a940321098b661a5a2738273217396718261a051a62186217621321061a5a27382732173a621321061a5a2732173507376a2a6219840321061a5849321738073a65363529741973198409140321084a787a38493a2735273217380739853954363728571a34150314031327087a3914387a175a1a4715471a371537143717031)) = box27686_9_gram724_run0 := by decide +kernel

private def box27686_9_gram724_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram724_run0.bind (run row27686Orientation.signs 32 0x7691967197619741763163b996b8b39898b697837632862198409140321086b963b9b39884a798b690a38493a983873280919671826186217621984086b984a798b661a521738732809196718261a621862176219840321086b998b661a5a27382732173809196718261a621862176219840321086b998b661a5a27382732173809196718261a62186217621a940321098b661a5a2738273217396718261a051a62186217621321061a5a27382732173a621321061a5a2732173507376a2a6219840321061a5849321738073))).map Grid.toRows)
private def box27686_9_gram724_run32 : Option (Grid 12) := box27686_9_gram724_run32Rows.map Grid.ofRows
private theorem box27686_9_gram724_run32_eq : (box27686_9_gram724_run0.bind (run row27686Orientation.signs 32 0x7691967197619741763163b996b8b39898b697837632862198409140321086b963b9b39884a798b690a38493a983873280919671826186217621984086b984a798b661a521738732809196718261a621862176219840321086b998b661a5a27382732173809196718261a621862176219840321086b998b661a5a27382732173809196718261a62186217621a940321098b661a5a2738273217396718261a051a62186217621321061a5a27382732173a621321061a5a2732173507376a2a6219840321061a5849321738073)) = box27686_9_gram724_run32 := by decide +kernel

private def box27686_9_gram724_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram724_run32.bind (run row27686Orientation.signs 32 0x7691967197619741763163b996b8b39898b697837632862198409140321086b963b9b39884a798b690a38493a983873280919671826186217621984086b984a798b661a521738732809196718261a621862176219840321086b998b661a5a27382732173809196718261a621862176219840321086b998b661a5a27382732173809196718261a62186217621))).map Grid.toRows)
private def box27686_9_gram724_run64 : Option (Grid 12) := box27686_9_gram724_run64Rows.map Grid.ofRows
private theorem box27686_9_gram724_run64_eq : (box27686_9_gram724_run32.bind (run row27686Orientation.signs 32 0x7691967197619741763163b996b8b39898b697837632862198409140321086b963b9b39884a798b690a38493a983873280919671826186217621984086b984a798b661a521738732809196718261a621862176219840321086b998b661a5a27382732173809196718261a621862176219840321086b998b661a5a27382732173809196718261a62186217621)) = box27686_9_gram724_run64 := by decide +kernel

private def box27686_9_gram724_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram724_run64.bind (run row27686Orientation.signs 32 0x7691967197619741763163b996b8b39898b697837632862198409140321086b963b9b39884a798b690a38493a983873280919671826186217621984086b984a798b661a52173873280919671))).map Grid.toRows)
private def box27686_9_gram724_run96 : Option (Grid 12) := box27686_9_gram724_run96Rows.map Grid.ofRows
private theorem box27686_9_gram724_run96_eq : (box27686_9_gram724_run64.bind (run row27686Orientation.signs 32 0x7691967197619741763163b996b8b39898b697837632862198409140321086b963b9b39884a798b690a38493a983873280919671826186217621984086b984a798b661a52173873280919671)) = box27686_9_gram724_run96 := by decide +kernel

private def box27686_9_gram724_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram724_run96.bind (run row27686Orientation.signs 6 0x7691967197619741763163b9))).map Grid.toRows)
private def box27686_9_gram724_run128 : Option (Grid 12) := box27686_9_gram724_run128Rows.map Grid.ofRows
private theorem box27686_9_gram724_run128_eq : (box27686_9_gram724_run96.bind (run row27686Orientation.signs 6 0x7691967197619741763163b9)) = box27686_9_gram724_run128 := by decide +kernel

private theorem box27686_9_gram724_run : box27686_9_gram720_right.bind (run row27686Orientation.signs 134 0x7691967197619741763163b996b8b39898b697837632862198409140321086b963b9b39884a798b690a38493a983873280919671826186217621984086b984a798b661a521738732809196718261a621862176219840321086b998b661a5a27382732173809196718261a621862176219840321086b998b661a5a27382732173809196718261a62186217621a940321098b661a5a2738273217396718261a051a62186217621321061a5a27382732173a621321061a5a2732173507376a2a6219840321061a5849321738073a65363529741973198409140321084a787a38493a2735273217380739853954363728571a34150314031327087a3914387a175a1a4715471a371537143717031) = box27686_9_gram724_run128 :=
  run_from_eq row27686Orientation.signs 32 102 0x7691967197619741763163b996b8b39898b697837632862198409140321086b963b9b39884a798b690a38493a983873280919671826186217621984086b984a798b661a521738732809196718261a621862176219840321086b998b661a5a27382732173809196718261a621862176219840321086b998b661a5a27382732173809196718261a62186217621a940321098b661a5a2738273217396718261a051a62186217621321061a5a27382732173a621321061a5a2732173507376a2a6219840321061a5849321738073a65363529741973198409140321084a787a38493a2735273217380739853954363728571a34150314031327087a3914387a175a1a4715471a371537143717031 box27686_9_gram724_run0_eq (run_from_eq row27686Orientation.signs 32 70 0x7691967197619741763163b996b8b39898b697837632862198409140321086b963b9b39884a798b690a38493a983873280919671826186217621984086b984a798b661a521738732809196718261a621862176219840321086b998b661a5a27382732173809196718261a621862176219840321086b998b661a5a27382732173809196718261a62186217621a940321098b661a5a2738273217396718261a051a62186217621321061a5a27382732173a621321061a5a2732173507376a2a6219840321061a5849321738073 box27686_9_gram724_run32_eq (run_from_eq row27686Orientation.signs 32 38 0x7691967197619741763163b996b8b39898b697837632862198409140321086b963b9b39884a798b690a38493a983873280919671826186217621984086b984a798b661a521738732809196718261a621862176219840321086b998b661a5a27382732173809196718261a621862176219840321086b998b661a5a27382732173809196718261a62186217621 box27686_9_gram724_run64_eq (run_from_eq row27686Orientation.signs 32 6 0x7691967197619741763163b996b8b39898b697837632862198409140321086b963b9b39884a798b690a38493a983873280919671826186217621984086b984a798b661a52173873280919671 box27686_9_gram724_run96_eq (box27686_9_gram724_run128_eq))))

def box27686_9_gram724 : Tree 12 := .close 134 0x7691967197619741763163b996b8b39898b697837632862198409140321086b963b9b39884a798b690a38493a983873280919671826186217621984086b984a798b661a521738732809196718261a621862176219840321086b998b661a5a27382732173809196718261a621862176219840321086b998b661a5a27382732173809196718261a62186217621a940321098b661a5a2738273217396718261a051a62186217621321061a5a27382732173a621321061a5a2732173507376a2a6219840321061a5849321738073a65363529741973198409140321084a787a38493a2735273217380739853954363728571a34150314031327087a3914387a175a1a4715471a371537143717031
private theorem box27686_9_gram724_checked : box27686_9_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram720_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram724_run (by decide +kernel)

def box27686_9_gram720 : Tree 12 := .split 0 0x0 1 7 (-76941210275702) box27686_9_gram721 box27686_9_gram724
private theorem box27686_9_gram720_checked : box27686_9_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram719_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram720_run box27686_9_gram720_left_eq box27686_9_gram720_right_eq box27686_9_gram721_checked box27686_9_gram724_checked

private def box27686_9_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram719_right.bind (run row27686Orientation.signs 3 0x87a3a3414371))).map Grid.toRows)
private def box27686_9_gram725_run0 : Option (Grid 12) := box27686_9_gram725_run0Rows.map Grid.ofRows
private theorem box27686_9_gram725_run0_eq : (box27686_9_gram719_right.bind (run row27686Orientation.signs 3 0x87a3a3414371)) = box27686_9_gram725_run0 := by decide +kernel

private theorem box27686_9_gram725_run : box27686_9_gram719_right.bind (run row27686Orientation.signs 3 0x87a3a3414371) = box27686_9_gram725_run0 :=
  box27686_9_gram725_run0_eq

private def box27686_9_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram725_run0 0 0 1 7 (-76941210275702) false).map Grid.toRows)
private def box27686_9_gram725_left : Option (Grid 12) := box27686_9_gram725_leftRows.map Grid.ofRows
private theorem box27686_9_gram725_left_eq : splitChild? row27686Orientation.signs box27686_9_gram725_run0 0 0 1 7 (-76941210275702) false = box27686_9_gram725_left := by decide +kernel

private def box27686_9_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram725_run0 0 0 1 7 (-76941210275702) true).map Grid.toRows)
private def box27686_9_gram725_right : Option (Grid 12) := box27686_9_gram725_rightRows.map Grid.ofRows
private theorem box27686_9_gram725_right_eq : splitChild? row27686Orientation.signs box27686_9_gram725_run0 0 0 1 7 (-76941210275702) true = box27686_9_gram725_right := by decide +kernel

private def box27686_9_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram725_left.bind (run row27686Orientation.signs 25 0x984084a7879384939840974084a787a38493217380738091a341973140313270981087a3807350739143a471a37143717031))).map Grid.toRows)
private def box27686_9_gram726_run0 : Option (Grid 12) := box27686_9_gram726_run0Rows.map Grid.ofRows
private theorem box27686_9_gram726_run0_eq : (box27686_9_gram725_left.bind (run row27686Orientation.signs 25 0x984084a7879384939840974084a787a38493217380738091a341973140313270981087a3807350739143a471a37143717031)) = box27686_9_gram726_run0 := by decide +kernel

private theorem box27686_9_gram726_run : box27686_9_gram725_left.bind (run row27686Orientation.signs 25 0x984084a7879384939840974084a787a38493217380738091a341973140313270981087a3807350739143a471a37143717031) = box27686_9_gram726_run0 :=
  box27686_9_gram726_run0_eq

private def box27686_9_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram726_run0 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram726_left : Option (Grid 12) := box27686_9_gram726_leftRows.map Grid.ofRows
private theorem box27686_9_gram726_left_eq : splitChild? row27686Orientation.signs box27686_9_gram726_run0 0 0 1 10 (147137857037959) false = box27686_9_gram726_left := by decide +kernel

private def box27686_9_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram726_run0 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram726_right : Option (Grid 12) := box27686_9_gram726_rightRows.map Grid.ofRows
private theorem box27686_9_gram726_right_eq : splitChild? row27686Orientation.signs box27686_9_gram726_run0 0 0 1 10 (147137857037959) true = box27686_9_gram726_right := by decide +kernel

private def box27686_9_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram726_left.bind (run row27686Orientation.signs 19 0x52b6b2a3b573b792b398b79492a3a98397839873a273527392a0a94087a3a07375a1a371a341))).map Grid.toRows)
private def box27686_9_gram727_run0 : Option (Grid 12) := box27686_9_gram727_run0Rows.map Grid.ofRows
private theorem box27686_9_gram727_run0_eq : (box27686_9_gram726_left.bind (run row27686Orientation.signs 19 0x52b6b2a3b573b792b398b79492a3a98397839873a273527392a0a94087a3a07375a1a371a341)) = box27686_9_gram727_run0 := by decide +kernel

private theorem box27686_9_gram727_run : box27686_9_gram726_left.bind (run row27686Orientation.signs 19 0x52b6b2a3b573b792b398b79492a3a98397839873a273527392a0a94087a3a07375a1a371a341) = box27686_9_gram727_run0 :=
  box27686_9_gram727_run0_eq

def box27686_9_gram727 : Tree 12 := .close 19 0x52b6b2a3b573b792b398b79492a3a98397839873a273527392a0a94087a3a07375a1a371a341
private theorem box27686_9_gram727_checked : box27686_9_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram726_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram727_run (by decide +kernel)

private def box27686_9_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram726_right.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740914061a590a387938273217376a2a0515031a62132a0a940974061a587a390a38793a983a2735371a341a621a94061a5a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_9_gram728_run0 : Option (Grid 12) := box27686_9_gram728_run0Rows.map Grid.ofRows
private theorem box27686_9_gram728_run0_eq : (box27686_9_gram726_right.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740914061a590a387938273217376a2a0515031a62132a0a940974061a587a390a38793a983a2735371a341a621a94061a5a273a07375a1a471a051a341)) = box27686_9_gram728_run0 := by decide +kernel

private def box27686_9_gram728_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram728_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6987396718621))).map Grid.toRows)
private def box27686_9_gram728_run32 : Option (Grid 12) := box27686_9_gram728_run32Rows.map Grid.ofRows
private theorem box27686_9_gram728_run32_eq : (box27686_9_gram728_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6987396718621)) = box27686_9_gram728_run32 := by decide +kernel

private theorem box27686_9_gram728_run : box27686_9_gram726_right.bind (run row27686Orientation.signs 38 0x86b996b898b698739671862176219740914061a590a387938273217376a2a0515031a62132a0a940974061a587a390a38793a983a2735371a341a621a94061a5a273a07375a1a471a051a341) = box27686_9_gram728_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b698739671862176219740914061a590a387938273217376a2a0515031a62132a0a940974061a587a390a38793a983a2735371a341a621a94061a5a273a07375a1a471a051a341 box27686_9_gram728_run0_eq (box27686_9_gram728_run32_eq)

def box27686_9_gram728 : Tree 12 := .close 38 0x86b996b898b698739671862176219740914061a590a387938273217376a2a0515031a62132a0a940974061a587a390a38793a983a2735371a341a621a94061a5a273a07375a1a471a051a341
private theorem box27686_9_gram728_checked : box27686_9_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram726_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram728_run (by decide +kernel)

def box27686_9_gram726 : Tree 12 := .split 25 0x984084a7879384939840974084a787a38493217380738091a341973140313270981087a3807350739143a471a37143717031 1 10 (147137857037959) box27686_9_gram727 box27686_9_gram728
private theorem box27686_9_gram726_checked : box27686_9_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram725_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram726_run box27686_9_gram726_left_eq box27686_9_gram726_right_eq box27686_9_gram727_checked box27686_9_gram728_checked

private def box27686_9_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram725_right.bind (run row27686Orientation.signs 32 0x762161a576a25031a62161a58493a621984061a582738073a653635253719741914084a787a3a2735273217350736372a34140313270914375a1a47143717031))).map Grid.toRows)
private def box27686_9_gram729_run0 : Option (Grid 12) := box27686_9_gram729_run0Rows.map Grid.ofRows
private theorem box27686_9_gram729_run0_eq : (box27686_9_gram725_right.bind (run row27686Orientation.signs 32 0x762161a576a25031a62161a58493a621984061a582738073a653635253719741914084a787a3a2735273217350736372a34140313270914375a1a47143717031)) = box27686_9_gram729_run0 := by decide +kernel

private theorem box27686_9_gram729_run : box27686_9_gram725_right.bind (run row27686Orientation.signs 32 0x762161a576a25031a62161a58493a621984061a582738073a653635253719741914084a787a3a2735273217350736372a34140313270914375a1a47143717031) = box27686_9_gram729_run0 :=
  box27686_9_gram729_run0_eq

private def box27686_9_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram729_run0 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram729_left : Option (Grid 12) := box27686_9_gram729_leftRows.map Grid.ofRows
private theorem box27686_9_gram729_left_eq : splitChild? row27686Orientation.signs box27686_9_gram729_run0 0 0 1 10 (147137857037959) false = box27686_9_gram729_left := by decide +kernel

private def box27686_9_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram729_run0 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram729_right : Option (Grid 12) := box27686_9_gram729_rightRows.map Grid.ofRows
private theorem box27686_9_gram729_right_eq : splitChild? row27686Orientation.signs box27686_9_gram729_run0 0 0 1 10 (147137857037959) true = box27686_9_gram729_right := by decide +kernel

private def box27686_9_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram729_left.bind (run row27686Orientation.signs 29 0x862186b996b898b686a582a398738573a27382738173217396718571a62132a09840974084a761a587a380a3a273a073a471a371a051a341a621))).map Grid.toRows)
private def box27686_9_gram730_run0 : Option (Grid 12) := box27686_9_gram730_run0Rows.map Grid.ofRows
private theorem box27686_9_gram730_run0_eq : (box27686_9_gram729_left.bind (run row27686Orientation.signs 29 0x862186b996b898b686a582a398738573a27382738173217396718571a62132a09840974084a761a587a380a3a273a073a471a371a051a341a621)) = box27686_9_gram730_run0 := by decide +kernel

private theorem box27686_9_gram730_run : box27686_9_gram729_left.bind (run row27686Orientation.signs 29 0x862186b996b898b686a582a398738573a27382738173217396718571a62132a09840974084a761a587a380a3a273a073a471a371a051a341a621) = box27686_9_gram730_run0 :=
  box27686_9_gram730_run0_eq

def box27686_9_gram730 : Tree 12 := .close 29 0x862186b996b898b686a582a398738573a27382738173217396718571a62132a09840974084a761a587a380a3a273a073a471a371a051a341a621
private theorem box27686_9_gram730_checked : box27686_9_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram729_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram730_run (by decide +kernel)

private def box27686_9_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram729_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a38287329671826197318621762132a098409740914086b998b661a590a38493a2738273217380739143967184718261a65197314031a621862132a0a9409840974084a743a761a587a3a273a073807387a182a1a471a651a051a341a621))).map Grid.toRows)
private def box27686_9_gram731_run0 : Option (Grid 12) := box27686_9_gram731_run0Rows.map Grid.ofRows
private theorem box27686_9_gram731_run0_eq : (box27686_9_gram729_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a38287329671826197318621762132a098409740914086b998b661a590a38493a2738273217380739143967184718261a65197314031a621862132a0a9409840974084a743a761a587a3a273a073807387a182a1a471a651a051a341a621)) = box27686_9_gram731_run0 := by decide +kernel

private def box27686_9_gram731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram731_run0.bind (run row27686Orientation.signs 19 0x409884a798b687a3a38287329671826197318621762132a098409740914086b998b661a590a3))).map Grid.toRows)
private def box27686_9_gram731_run32 : Option (Grid 12) := box27686_9_gram731_run32Rows.map Grid.ofRows
private theorem box27686_9_gram731_run32_eq : (box27686_9_gram731_run0.bind (run row27686Orientation.signs 19 0x409884a798b687a3a38287329671826197318621762132a098409740914086b998b661a590a3)) = box27686_9_gram731_run32 := by decide +kernel

private theorem box27686_9_gram731_run : box27686_9_gram729_right.bind (run row27686Orientation.signs 51 0x409884a798b687a3a38287329671826197318621762132a098409740914086b998b661a590a38493a2738273217380739143967184718261a65197314031a621862132a0a9409840974084a743a761a587a3a273a073807387a182a1a471a651a051a341a621) = box27686_9_gram731_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x409884a798b687a3a38287329671826197318621762132a098409740914086b998b661a590a38493a2738273217380739143967184718261a65197314031a621862132a0a9409840974084a743a761a587a3a273a073807387a182a1a471a651a051a341a621 box27686_9_gram731_run0_eq (box27686_9_gram731_run32_eq)

def box27686_9_gram731 : Tree 12 := .close 51 0x409884a798b687a3a38287329671826197318621762132a098409740914086b998b661a590a38493a2738273217380739143967184718261a65197314031a621862132a0a9409840974084a743a761a587a3a273a073807387a182a1a471a651a051a341a621
private theorem box27686_9_gram731_checked : box27686_9_gram731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram729_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram731_run (by decide +kernel)

def box27686_9_gram729 : Tree 12 := .split 32 0x762161a576a25031a62161a58493a621984061a582738073a653635253719741914084a787a3a2735273217350736372a34140313270914375a1a47143717031 1 10 (147137857037959) box27686_9_gram730 box27686_9_gram731
private theorem box27686_9_gram729_checked : box27686_9_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram725_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram729_run box27686_9_gram729_left_eq box27686_9_gram729_right_eq box27686_9_gram730_checked box27686_9_gram731_checked

def box27686_9_gram725 : Tree 12 := .split 3 0x87a3a3414371 1 7 (-76941210275702) box27686_9_gram726 box27686_9_gram729
private theorem box27686_9_gram725_checked : box27686_9_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram719_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram725_run box27686_9_gram725_left_eq box27686_9_gram725_right_eq box27686_9_gram726_checked box27686_9_gram729_checked

def box27686_9_gram719 : Tree 12 := .split 2 0xa471a941 3 7 (25102864344801) box27686_9_gram720 box27686_9_gram725
private theorem box27686_9_gram719_checked : box27686_9_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram711_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram719_run box27686_9_gram719_left_eq box27686_9_gram719_right_eq box27686_9_gram720_checked box27686_9_gram725_checked

def box27686_9_gram711 : Tree 12 := .split 5 0x92309541437575a15471 1 10 (135438415910916) box27686_9_gram712 box27686_9_gram719
theorem box27686_9_gram711_checked : box27686_9_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram689_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram711_run box27686_9_gram711_left_eq box27686_9_gram711_right_eq box27686_9_gram712_checked box27686_9_gram719_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
