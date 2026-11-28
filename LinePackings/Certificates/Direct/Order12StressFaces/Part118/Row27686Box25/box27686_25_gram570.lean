module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram569_left.bind (run row27686Orientation.signs 3 0x75a3a3715371))).map Grid.toRows)
private def box27686_25_gram570_run0 : Option (Grid 12) := box27686_25_gram570_run0Rows.map Grid.ofRows
private theorem box27686_25_gram570_run0_eq : (box27686_25_gram569_left.bind (run row27686Orientation.signs 3 0x75a3a3715371)) = box27686_25_gram570_run0 := by decide +kernel

private theorem box27686_25_gram570_run : box27686_25_gram569_left.bind (run row27686Orientation.signs 3 0x75a3a3715371) = box27686_25_gram570_run0 :=
  box27686_25_gram570_run0_eq

private def box27686_25_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram570_run0 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram570_left : Option (Grid 12) := box27686_25_gram570_leftRows.map Grid.ofRows
private theorem box27686_25_gram570_left_eq : splitChild? row27686Orientation.signs box27686_25_gram570_run0 0 0 1 7 (-106521794291262) false = box27686_25_gram570_left := by decide +kernel

private def box27686_25_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram570_run0 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram570_right : Option (Grid 12) := box27686_25_gram570_rightRows.map Grid.ofRows
private theorem box27686_25_gram570_right_eq : splitChild? row27686Orientation.signs box27686_25_gram570_run0 0 0 1 7 (-106521794291262) true = box27686_25_gram570_right := by decide +kernel

private def box27686_25_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram570_left.bind (run row27686Orientation.signs 22 0xb398879398739173974090739840974080a384939871847140313270974087a38493a073a371437197417031))).map Grid.toRows)
private def box27686_25_gram571_run0 : Option (Grid 12) := box27686_25_gram571_run0Rows.map Grid.ofRows
private theorem box27686_25_gram571_run0_eq : (box27686_25_gram570_left.bind (run row27686Orientation.signs 22 0xb398879398739173974090739840974080a384939871847140313270974087a38493a073a371437197417031)) = box27686_25_gram571_run0 := by decide +kernel

private theorem box27686_25_gram571_run : box27686_25_gram570_left.bind (run row27686Orientation.signs 22 0xb398879398739173974090739840974080a384939871847140313270974087a38493a073a371437197417031) = box27686_25_gram571_run0 :=
  box27686_25_gram571_run0_eq

private def box27686_25_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram571_run0 0 0 1 10 (151801487603032) false).map Grid.toRows)
private def box27686_25_gram571_left : Option (Grid 12) := box27686_25_gram571_leftRows.map Grid.ofRows
private theorem box27686_25_gram571_left_eq : splitChild? row27686Orientation.signs box27686_25_gram571_run0 0 0 1 10 (151801487603032) false = box27686_25_gram571_left := by decide +kernel

private def box27686_25_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram571_run0 0 0 1 10 (151801487603032) true).map Grid.toRows)
private def box27686_25_gram571_right : Option (Grid 12) := box27686_25_gram571_rightRows.map Grid.ofRows
private theorem box27686_25_gram571_right_eq : splitChild? row27686Orientation.signs box27686_25_gram571_run0 0 0 1 10 (151801487603032) true = box27686_25_gram571_right := by decide +kernel

private def box27686_25_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram571_left.bind (run row27686Orientation.signs 8 0x974091409083809180a3a04175a1a471))).map Grid.toRows)
private def box27686_25_gram572_run0 : Option (Grid 12) := box27686_25_gram572_run0Rows.map Grid.ofRows
private theorem box27686_25_gram572_run0_eq : (box27686_25_gram571_left.bind (run row27686Orientation.signs 8 0x974091409083809180a3a04175a1a471)) = box27686_25_gram572_run0 := by decide +kernel

private theorem box27686_25_gram572_run : box27686_25_gram571_left.bind (run row27686Orientation.signs 8 0x974091409083809180a3a04175a1a471) = box27686_25_gram572_run0 :=
  box27686_25_gram572_run0_eq

private def box27686_25_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram572_run0 0 0 3 7 (-21638808480306) false).map Grid.toRows)
private def box27686_25_gram572_left : Option (Grid 12) := box27686_25_gram572_leftRows.map Grid.ofRows
private theorem box27686_25_gram572_left_eq : splitChild? row27686Orientation.signs box27686_25_gram572_run0 0 0 3 7 (-21638808480306) false = box27686_25_gram572_left := by decide +kernel

private def box27686_25_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram572_run0 0 0 3 7 (-21638808480306) true).map Grid.toRows)
private def box27686_25_gram572_right : Option (Grid 12) := box27686_25_gram572_rightRows.map Grid.ofRows
private theorem box27686_25_gram572_right_eq : splitChild? row27686Orientation.signs box27686_25_gram572_run0 0 0 3 7 (-21638808480306) true = box27686_25_gram572_right := by decide +kernel

private def box27686_25_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram572_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b3a9a9b8b7a8b398b198879398738173ba813270a9409740b19887a38793b1939873527391738173a073a37153717031))).map Grid.toRows)
private def box27686_25_gram573_run0 : Option (Grid 12) := box27686_25_gram573_run0Rows.map Grid.ofRows
private theorem box27686_25_gram573_run0_eq : (box27686_25_gram572_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b3a9a9b8b7a8b398b198879398738173ba813270a9409740b19887a38793b1939873527391738173a073a37153717031)) = box27686_25_gram573_run0 := by decide +kernel

private theorem box27686_25_gram573_run : box27686_25_gram572_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b3a9a9b8b7a8b398b198879398738173ba813270a9409740b19887a38793b1939873527391738173a073a37153717031) = box27686_25_gram573_run0 :=
  box27686_25_gram573_run0_eq

def box27686_25_gram573 : Tree 12 := .close 29 0x52b6b265b573b273b781b3a9a9b8b7a8b398b198879398738173ba813270a9409740b19887a38793b1939873527391738173a073a37153717031
private theorem box27686_25_gram573_checked : box27686_25_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram572_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram573_run (by decide +kernel)

private def box27686_25_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram572_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b573b273b732b781b3a9a9b8b7a8b2a8b398b198b26587939873b573a273827352732173ba81b78153713270a9409740b398b198b79487a375a38793b1939783987391738173a073a37153717031))).map Grid.toRows)
private def box27686_25_gram574_run0 : Option (Grid 12) := box27686_25_gram574_run0Rows.map Grid.ofRows
private theorem box27686_25_gram574_run0_eq : (box27686_25_gram572_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b573b273b732b781b3a9a9b8b7a8b2a8b398b198b26587939873b573a273827352732173ba81b78153713270a9409740b398b198b79487a375a38793b1939783987391738173a073a37153717031)) = box27686_25_gram574_run0 := by decide +kernel

private def box27686_25_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram574_run0.bind (run row27686Orientation.signs 10 0xa15252b6b265b573b273b732b781b3a9a9b8b7a8))).map Grid.toRows)
private def box27686_25_gram574_run32 : Option (Grid 12) := box27686_25_gram574_run32Rows.map Grid.ofRows
private theorem box27686_25_gram574_run32_eq : (box27686_25_gram574_run0.bind (run row27686Orientation.signs 10 0xa15252b6b265b573b273b732b781b3a9a9b8b7a8)) = box27686_25_gram574_run32 := by decide +kernel

private theorem box27686_25_gram574_run : box27686_25_gram572_right.bind (run row27686Orientation.signs 42 0xa15252b6b265b573b273b732b781b3a9a9b8b7a8b2a8b398b198b26587939873b573a273827352732173ba81b78153713270a9409740b398b198b79487a375a38793b1939783987391738173a073a37153717031) = box27686_25_gram574_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa15252b6b265b573b273b732b781b3a9a9b8b7a8b2a8b398b198b26587939873b573a273827352732173ba81b78153713270a9409740b398b198b79487a375a38793b1939783987391738173a073a37153717031 box27686_25_gram574_run0_eq (box27686_25_gram574_run32_eq)

def box27686_25_gram574 : Tree 12 := .close 42 0xa15252b6b265b573b273b732b781b3a9a9b8b7a8b2a8b398b198b26587939873b573a273827352732173ba81b78153713270a9409740b398b198b79487a375a38793b1939783987391738173a073a37153717031
private theorem box27686_25_gram574_checked : box27686_25_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram572_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram574_run (by decide +kernel)

def box27686_25_gram572 : Tree 12 := .split 8 0x974091409083809180a3a04175a1a471 3 7 (-21638808480306) box27686_25_gram573 box27686_25_gram574
private theorem box27686_25_gram572_checked : box27686_25_gram572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram571_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram572_run box27686_25_gram572_left_eq box27686_25_gram572_right_eq box27686_25_gram573_checked box27686_25_gram574_checked

private def box27686_25_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram571_right.bind (run row27686Orientation.signs 32 0xa3b9a3b8b387b375ba93b793b375b793b573b732a940b375b26590a3b573b79292a0a9b8b7a8b265b573ba81b781b7a8b198b193ba8352735371a9409740b39875a390a398735371a041a94087a3a27375a1a471a371a031))).map Grid.toRows)
private def box27686_25_gram575_run0 : Option (Grid 12) := box27686_25_gram575_run0Rows.map Grid.ofRows
private theorem box27686_25_gram575_run0_eq : (box27686_25_gram571_right.bind (run row27686Orientation.signs 32 0xa3b9a3b8b387b375ba93b793b375b793b573b732a940b375b26590a3b573b79292a0a9b8b7a8b265b573ba81b781b7a8b198b193ba8352735371a9409740b39875a390a398735371a041a94087a3a27375a1a471a371a031)) = box27686_25_gram575_run0 := by decide +kernel

private def box27686_25_gram575_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram575_run0.bind (run row27686Orientation.signs 12 0xa3b9a3b8b387b375ba93b793b375b793b573b732a940b375))).map Grid.toRows)
private def box27686_25_gram575_run32 : Option (Grid 12) := box27686_25_gram575_run32Rows.map Grid.ofRows
private theorem box27686_25_gram575_run32_eq : (box27686_25_gram575_run0.bind (run row27686Orientation.signs 12 0xa3b9a3b8b387b375ba93b793b375b793b573b732a940b375)) = box27686_25_gram575_run32 := by decide +kernel

private theorem box27686_25_gram575_run : box27686_25_gram571_right.bind (run row27686Orientation.signs 44 0xa3b9a3b8b387b375ba93b793b375b793b573b732a940b375b26590a3b573b79292a0a9b8b7a8b265b573ba81b781b7a8b198b193ba8352735371a9409740b39875a390a398735371a041a94087a3a27375a1a471a371a031) = box27686_25_gram575_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xa3b9a3b8b387b375ba93b793b375b793b573b732a940b375b26590a3b573b79292a0a9b8b7a8b265b573ba81b781b7a8b198b193ba8352735371a9409740b39875a390a398735371a041a94087a3a27375a1a471a371a031 box27686_25_gram575_run0_eq (box27686_25_gram575_run32_eq)

def box27686_25_gram575 : Tree 12 := .close 44 0xa3b9a3b8b387b375ba93b793b375b793b573b732a940b375b26590a3b573b79292a0a9b8b7a8b265b573ba81b781b7a8b198b193ba8352735371a9409740b39875a390a398735371a041a94087a3a27375a1a471a371a031
private theorem box27686_25_gram575_checked : box27686_25_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram571_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram575_run (by decide +kernel)

def box27686_25_gram571 : Tree 12 := .split 22 0xb398879398739173974090739840974080a384939871847140313270974087a38493a073a371437197417031 1 10 (151801487603032) box27686_25_gram572 box27686_25_gram575
private theorem box27686_25_gram571_checked : box27686_25_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram570_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram571_run box27686_25_gram571_left_eq box27686_25_gram571_right_eq box27686_25_gram572_checked box27686_25_gram575_checked

private def box27686_25_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram570_right.bind (run row27686Orientation.signs 30 0x91738041b398879384939873973198409740914080a38471a0414031327087a38493a073807350739853954387a1a4715471a3715371437197417031))).map Grid.toRows)
private def box27686_25_gram576_run0 : Option (Grid 12) := box27686_25_gram576_run0Rows.map Grid.ofRows
private theorem box27686_25_gram576_run0_eq : (box27686_25_gram570_right.bind (run row27686Orientation.signs 30 0x91738041b398879384939873973198409740914080a38471a0414031327087a38493a073807350739853954387a1a4715471a3715371437197417031)) = box27686_25_gram576_run0 := by decide +kernel

private theorem box27686_25_gram576_run : box27686_25_gram570_right.bind (run row27686Orientation.signs 30 0x91738041b398879384939873973198409740914080a38471a0414031327087a38493a073807350739853954387a1a4715471a3715371437197417031) = box27686_25_gram576_run0 :=
  box27686_25_gram576_run0_eq

private def box27686_25_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram576_run0 0 0 1 10 (151801487603032) false).map Grid.toRows)
private def box27686_25_gram576_left : Option (Grid 12) := box27686_25_gram576_leftRows.map Grid.ofRows
private theorem box27686_25_gram576_left_eq : splitChild? row27686Orientation.signs box27686_25_gram576_run0 0 0 1 10 (151801487603032) false = box27686_25_gram576_left := by decide +kernel

private def box27686_25_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram576_run0 0 0 1 10 (151801487603032) true).map Grid.toRows)
private def box27686_25_gram576_right : Option (Grid 12) := box27686_25_gram576_rightRows.map Grid.ofRows
private theorem box27686_25_gram576_right_eq : splitChild? row27686Orientation.signs box27686_25_gram576_run0 0 0 1 10 (151801487603032) true = box27686_25_gram576_right := by decide +kernel

private def box27686_25_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram576_left.bind (run row27686Orientation.signs 7 0x63206052a041a940527375a1a471))).map Grid.toRows)
private def box27686_25_gram577_run0 : Option (Grid 12) := box27686_25_gram577_run0Rows.map Grid.ofRows
private theorem box27686_25_gram577_run0_eq : (box27686_25_gram576_left.bind (run row27686Orientation.signs 7 0x63206052a041a940527375a1a471)) = box27686_25_gram577_run0 := by decide +kernel

private theorem box27686_25_gram577_run : box27686_25_gram576_left.bind (run row27686Orientation.signs 7 0x63206052a041a940527375a1a471) = box27686_25_gram577_run0 :=
  box27686_25_gram577_run0_eq

private def box27686_25_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram577_run0 0 0 3 7 (-21638808480306) false).map Grid.toRows)
private def box27686_25_gram577_left : Option (Grid 12) := box27686_25_gram577_leftRows.map Grid.ofRows
private theorem box27686_25_gram577_left_eq : splitChild? row27686Orientation.signs box27686_25_gram577_run0 0 0 3 7 (-21638808480306) false = box27686_25_gram577_left := by decide +kernel

private def box27686_25_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram577_run0 0 0 3 7 (-21638808480306) true).map Grid.toRows)
private def box27686_25_gram577_right : Option (Grid 12) := box27686_25_gram577_rightRows.map Grid.ofRows
private theorem box27686_25_gram577_right_eq : splitChild? row27686Orientation.signs box27686_25_gram577_run0 0 0 3 7 (-21638808480306) true = box27686_25_gram577_right := by decide +kernel

private def box27686_25_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram577_left.bind (run row27686Orientation.signs 32 0x76535362763263b996b8b375b793b573b792b3529621862192a0961086b9b7a8b39861a5b26592a3ba839873b573827391738173a65363526052a940974091409610b39861a5b7948793b78390839873a273527391732173a6536352605253718041973150314031327097409140b39887a375a390a380a387938493a98398735273a073a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram578_run0 : Option (Grid 12) := box27686_25_gram578_run0Rows.map Grid.ofRows
private theorem box27686_25_gram578_run0_eq : (box27686_25_gram577_left.bind (run row27686Orientation.signs 32 0x76535362763263b996b8b375b793b573b792b3529621862192a0961086b9b7a8b39861a5b26592a3ba839873b573827391738173a65363526052a940974091409610b39861a5b7948793b78390839873a273527391732173a6536352605253718041973150314031327097409140b39887a375a390a380a387938493a98398735273a073a3715371437170313270)) = box27686_25_gram578_run0 := by decide +kernel

private def box27686_25_gram578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram578_run0.bind (run row27686Orientation.signs 32 0x76535362763263b996b8b375b793b573b792b3529621862192a0961086b9b7a8b39861a5b26592a3ba839873b573827391738173a65363526052a940974091409610b39861a5b7948793b7839083))).map Grid.toRows)
private def box27686_25_gram578_run32 : Option (Grid 12) := box27686_25_gram578_run32Rows.map Grid.ofRows
private theorem box27686_25_gram578_run32_eq : (box27686_25_gram578_run0.bind (run row27686Orientation.signs 32 0x76535362763263b996b8b375b793b573b792b3529621862192a0961086b9b7a8b39861a5b26592a3ba839873b573827391738173a65363526052a940974091409610b39861a5b7948793b7839083)) = box27686_25_gram578_run32 := by decide +kernel

private def box27686_25_gram578_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram578_run32.bind (run row27686Orientation.signs 7 0x76535362763263b996b8b375b793))).map Grid.toRows)
private def box27686_25_gram578_run64 : Option (Grid 12) := box27686_25_gram578_run64Rows.map Grid.ofRows
private theorem box27686_25_gram578_run64_eq : (box27686_25_gram578_run32.bind (run row27686Orientation.signs 7 0x76535362763263b996b8b375b793)) = box27686_25_gram578_run64 := by decide +kernel

private theorem box27686_25_gram578_run : box27686_25_gram577_left.bind (run row27686Orientation.signs 71 0x76535362763263b996b8b375b793b573b792b3529621862192a0961086b9b7a8b39861a5b26592a3ba839873b573827391738173a65363526052a940974091409610b39861a5b7948793b78390839873a273527391732173a6536352605253718041973150314031327097409140b39887a375a390a380a387938493a98398735273a073a3715371437170313270) = box27686_25_gram578_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x76535362763263b996b8b375b793b573b792b3529621862192a0961086b9b7a8b39861a5b26592a3ba839873b573827391738173a65363526052a940974091409610b39861a5b7948793b78390839873a273527391732173a6536352605253718041973150314031327097409140b39887a375a390a380a387938493a98398735273a073a3715371437170313270 box27686_25_gram578_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x76535362763263b996b8b375b793b573b792b3529621862192a0961086b9b7a8b39861a5b26592a3ba839873b573827391738173a65363526052a940974091409610b39861a5b7948793b7839083 box27686_25_gram578_run32_eq (box27686_25_gram578_run64_eq))

def box27686_25_gram578 : Tree 12 := .close 71 0x76535362763263b996b8b375b793b573b792b3529621862192a0961086b9b7a8b39861a5b26592a3ba839873b573827391738173a65363526052a940974091409610b39861a5b7948793b78390839873a273527391732173a6536352605253718041973150314031327097409140b39887a375a390a380a387938493a98398735273a073a3715371437170313270
private theorem box27686_25_gram578_checked : box27686_25_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram577_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram578_run (by decide +kernel)

private def box27686_25_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram577_right.bind (run row27686Orientation.signs 32 0x7693967376536352763263b95296b37592a39673b732763263b9a9b8b375b573b792ba32b7a895b6b265b573b792ba32b7a8b265b5737653b792ba32b265b79492a3b573b79292a0a9409740961061a5b265b79492a39083b57395738073a653635260525031a9409740b398b7948793b78390839873a2735273917380735371804132709740b39887a375a38793908398738173a0738073a37153717031))).map Grid.toRows)
private def box27686_25_gram579_run0 : Option (Grid 12) := box27686_25_gram579_run0Rows.map Grid.ofRows
private theorem box27686_25_gram579_run0_eq : (box27686_25_gram577_right.bind (run row27686Orientation.signs 32 0x7693967376536352763263b95296b37592a39673b732763263b9a9b8b375b573b792ba32b7a895b6b265b573b792ba32b7a8b265b5737653b792ba32b265b79492a3b573b79292a0a9409740961061a5b265b79492a39083b57395738073a653635260525031a9409740b398b7948793b78390839873a2735273917380735371804132709740b39887a375a38793908398738173a0738073a37153717031)) = box27686_25_gram579_run0 := by decide +kernel

private def box27686_25_gram579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram579_run0.bind (run row27686Orientation.signs 32 0x7693967376536352763263b95296b37592a39673b732763263b9a9b8b375b573b792ba32b7a895b6b265b573b792ba32b7a8b265b5737653b792ba32b265b79492a3b573b79292a0a9409740961061a5b265b79492a39083b57395738073))).map Grid.toRows)
private def box27686_25_gram579_run32 : Option (Grid 12) := box27686_25_gram579_run32Rows.map Grid.ofRows
private theorem box27686_25_gram579_run32_eq : (box27686_25_gram579_run0.bind (run row27686Orientation.signs 32 0x7693967376536352763263b95296b37592a39673b732763263b9a9b8b375b573b792ba32b7a895b6b265b573b792ba32b7a8b265b5737653b792ba32b265b79492a3b573b79292a0a9409740961061a5b265b79492a39083b57395738073)) = box27686_25_gram579_run32 := by decide +kernel

private def box27686_25_gram579_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram579_run32.bind (run row27686Orientation.signs 15 0x7693967376536352763263b95296b37592a39673b732763263b9a9b8b375))).map Grid.toRows)
private def box27686_25_gram579_run64 : Option (Grid 12) := box27686_25_gram579_run64Rows.map Grid.ofRows
private theorem box27686_25_gram579_run64_eq : (box27686_25_gram579_run32.bind (run row27686Orientation.signs 15 0x7693967376536352763263b95296b37592a39673b732763263b9a9b8b375)) = box27686_25_gram579_run64 := by decide +kernel

private theorem box27686_25_gram579_run : box27686_25_gram577_right.bind (run row27686Orientation.signs 79 0x7693967376536352763263b95296b37592a39673b732763263b9a9b8b375b573b792ba32b7a895b6b265b573b792ba32b7a8b265b5737653b792ba32b265b79492a3b573b79292a0a9409740961061a5b265b79492a39083b57395738073a653635260525031a9409740b398b7948793b78390839873a2735273917380735371804132709740b39887a375a38793908398738173a0738073a37153717031) = box27686_25_gram579_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x7693967376536352763263b95296b37592a39673b732763263b9a9b8b375b573b792ba32b7a895b6b265b573b792ba32b7a8b265b5737653b792ba32b265b79492a3b573b79292a0a9409740961061a5b265b79492a39083b57395738073a653635260525031a9409740b398b7948793b78390839873a2735273917380735371804132709740b39887a375a38793908398738173a0738073a37153717031 box27686_25_gram579_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x7693967376536352763263b95296b37592a39673b732763263b9a9b8b375b573b792ba32b7a895b6b265b573b792ba32b7a8b265b5737653b792ba32b265b79492a3b573b79292a0a9409740961061a5b265b79492a39083b57395738073 box27686_25_gram579_run32_eq (box27686_25_gram579_run64_eq))

def box27686_25_gram579 : Tree 12 := .close 79 0x7693967376536352763263b95296b37592a39673b732763263b9a9b8b375b573b792ba32b7a895b6b265b573b792ba32b7a8b265b5737653b792ba32b265b79492a3b573b79292a0a9409740961061a5b265b79492a39083b57395738073a653635260525031a9409740b398b7948793b78390839873a2735273917380735371804132709740b39887a375a38793908398738173a0738073a37153717031
private theorem box27686_25_gram579_checked : box27686_25_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram577_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram579_run (by decide +kernel)

def box27686_25_gram577 : Tree 12 := .split 7 0x63206052a041a940527375a1a471 3 7 (-21638808480306) box27686_25_gram578 box27686_25_gram579
private theorem box27686_25_gram577_checked : box27686_25_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram576_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram577_run box27686_25_gram577_left_eq box27686_25_gram577_right_eq box27686_25_gram578_checked box27686_25_gram579_checked

private def box27686_25_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram576_right.bind (run row27686Orientation.signs 32 0xb7535372b562b352b790b2a852b6b265b06590a3b5738273b7926072b562b26132a0ba90a9b8b7a8b2a861a5b265b165b06592a390a3b573a273827352732173a65360a276926352605282a1ba81b7815041503192a032a0a9409740b7a8b19861a592a390a3b193a27352732173a6536352ba815471537132a0a94091406320b398a67575a390a3b193b0839873a2735273605287a15371a03132a0a94097409140b3a887a381a390a380a3a983a273527375a1a471a371a031))).map Grid.toRows)
private def box27686_25_gram580_run0 : Option (Grid 12) := box27686_25_gram580_run0Rows.map Grid.ofRows
private theorem box27686_25_gram580_run0_eq : (box27686_25_gram576_right.bind (run row27686Orientation.signs 32 0xb7535372b562b352b790b2a852b6b265b06590a3b5738273b7926072b562b26132a0ba90a9b8b7a8b2a861a5b265b165b06592a390a3b573a273827352732173a65360a276926352605282a1ba81b7815041503192a032a0a9409740b7a8b19861a592a390a3b193a27352732173a6536352ba815471537132a0a94091406320b398a67575a390a3b193b0839873a2735273605287a15371a03132a0a94097409140b3a887a381a390a380a3a983a273527375a1a471a371a031)) = box27686_25_gram580_run0 := by decide +kernel

private def box27686_25_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram580_run0.bind (run row27686Orientation.signs 32 0xb7535372b562b352b790b2a852b6b265b06590a3b5738273b7926072b562b26132a0ba90a9b8b7a8b2a861a5b265b165b06592a390a3b573a273827352732173a65360a276926352605282a1ba81b7815041503192a032a0a9409740b7a8b19861a592a390a3b193a27352732173a6536352ba815471537132a0))).map Grid.toRows)
private def box27686_25_gram580_run32 : Option (Grid 12) := box27686_25_gram580_run32Rows.map Grid.ofRows
private theorem box27686_25_gram580_run32_eq : (box27686_25_gram580_run0.bind (run row27686Orientation.signs 32 0xb7535372b562b352b790b2a852b6b265b06590a3b5738273b7926072b562b26132a0ba90a9b8b7a8b2a861a5b265b165b06592a390a3b573a273827352732173a65360a276926352605282a1ba81b7815041503192a032a0a9409740b7a8b19861a592a390a3b193a27352732173a6536352ba815471537132a0)) = box27686_25_gram580_run32 := by decide +kernel

private def box27686_25_gram580_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram580_run32.bind (run row27686Orientation.signs 29 0xb7535372b562b352b790b2a852b6b265b06590a3b5738273b7926072b562b26132a0ba90a9b8b7a8b2a861a5b265b165b06592a390a3b573a273))).map Grid.toRows)
private def box27686_25_gram580_run64 : Option (Grid 12) := box27686_25_gram580_run64Rows.map Grid.ofRows
private theorem box27686_25_gram580_run64_eq : (box27686_25_gram580_run32.bind (run row27686Orientation.signs 29 0xb7535372b562b352b790b2a852b6b265b06590a3b5738273b7926072b562b26132a0ba90a9b8b7a8b2a861a5b265b165b06592a390a3b573a273)) = box27686_25_gram580_run64 := by decide +kernel

private theorem box27686_25_gram580_run : box27686_25_gram576_right.bind (run row27686Orientation.signs 93 0xb7535372b562b352b790b2a852b6b265b06590a3b5738273b7926072b562b26132a0ba90a9b8b7a8b2a861a5b265b165b06592a390a3b573a273827352732173a65360a276926352605282a1ba81b7815041503192a032a0a9409740b7a8b19861a592a390a3b193a27352732173a6536352ba815471537132a0a94091406320b398a67575a390a3b193b0839873a2735273605287a15371a03132a0a94097409140b3a887a381a390a380a3a983a273527375a1a471a371a031) = box27686_25_gram580_run64 :=
  run_from_eq row27686Orientation.signs 32 61 0xb7535372b562b352b790b2a852b6b265b06590a3b5738273b7926072b562b26132a0ba90a9b8b7a8b2a861a5b265b165b06592a390a3b573a273827352732173a65360a276926352605282a1ba81b7815041503192a032a0a9409740b7a8b19861a592a390a3b193a27352732173a6536352ba815471537132a0a94091406320b398a67575a390a3b193b0839873a2735273605287a15371a03132a0a94097409140b3a887a381a390a380a3a983a273527375a1a471a371a031 box27686_25_gram580_run0_eq (run_from_eq row27686Orientation.signs 32 29 0xb7535372b562b352b790b2a852b6b265b06590a3b5738273b7926072b562b26132a0ba90a9b8b7a8b2a861a5b265b165b06592a390a3b573a273827352732173a65360a276926352605282a1ba81b7815041503192a032a0a9409740b7a8b19861a592a390a3b193a27352732173a6536352ba815471537132a0 box27686_25_gram580_run32_eq (box27686_25_gram580_run64_eq))

def box27686_25_gram580 : Tree 12 := .close 93 0xb7535372b562b352b790b2a852b6b265b06590a3b5738273b7926072b562b26132a0ba90a9b8b7a8b2a861a5b265b165b06592a390a3b573a273827352732173a65360a276926352605282a1ba81b7815041503192a032a0a9409740b7a8b19861a592a390a3b193a27352732173a6536352ba815471537132a0a94091406320b398a67575a390a3b193b0839873a2735273605287a15371a03132a0a94097409140b3a887a381a390a380a3a983a273527375a1a471a371a031
private theorem box27686_25_gram580_checked : box27686_25_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram576_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram580_run (by decide +kernel)

def box27686_25_gram576 : Tree 12 := .split 30 0x91738041b398879384939873973198409740914080a38471a0414031327087a38493a073807350739853954387a1a4715471a3715371437197417031 1 10 (151801487603032) box27686_25_gram577 box27686_25_gram580
private theorem box27686_25_gram576_checked : box27686_25_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram570_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram576_run box27686_25_gram576_left_eq box27686_25_gram576_right_eq box27686_25_gram577_checked box27686_25_gram580_checked

def box27686_25_gram570 : Tree 12 := .split 3 0x75a3a3715371 1 7 (-106521794291262) box27686_25_gram571 box27686_25_gram576
theorem box27686_25_gram570_checked : box27686_25_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram569_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram570_run box27686_25_gram570_left_eq box27686_25_gram570_right_eq box27686_25_gram571_checked box27686_25_gram576_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
