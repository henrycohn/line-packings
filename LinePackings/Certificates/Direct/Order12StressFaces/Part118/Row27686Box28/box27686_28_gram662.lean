module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram661_left.bind (run row27686Orientation.signs 3 0x87a375a3a371))).map Grid.toRows)
private def box27686_28_gram662_run0 : Option (Grid 12) := box27686_28_gram662_run0Rows.map Grid.ofRows
private theorem box27686_28_gram662_run0_eq : (box27686_28_gram661_left.bind (run row27686Orientation.signs 3 0x87a375a3a371)) = box27686_28_gram662_run0 := by decide +kernel

private theorem box27686_28_gram662_run : box27686_28_gram661_left.bind (run row27686Orientation.signs 3 0x87a375a3a371) = box27686_28_gram662_run0 :=
  box27686_28_gram662_run0_eq

private def box27686_28_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram662_run0 0 0 1 7 (-107688636678230) false).map Grid.toRows)
private def box27686_28_gram662_left : Option (Grid 12) := box27686_28_gram662_leftRows.map Grid.ofRows
private theorem box27686_28_gram662_left_eq : splitChild? row27686Orientation.signs box27686_28_gram662_run0 0 0 1 7 (-107688636678230) false = box27686_28_gram662_left := by decide +kernel

private def box27686_28_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram662_run0 0 0 1 7 (-107688636678230) true).map Grid.toRows)
private def box27686_28_gram662_right : Option (Grid 12) := box27686_28_gram662_rightRows.map Grid.ofRows
private theorem box27686_28_gram662_right_eq : splitChild? row27686Orientation.signs box27686_28_gram662_run0 0 0 1 7 (-107688636678230) true = box27686_28_gram662_right := by decide +kernel

private def box27686_28_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram662_left.bind (run row27686Orientation.signs 17 0x87939840974084938091847140319810849380739853954391435471437197417031))).map Grid.toRows)
private def box27686_28_gram663_run0 : Option (Grid 12) := box27686_28_gram663_run0Rows.map Grid.ofRows
private theorem box27686_28_gram663_run0_eq : (box27686_28_gram662_left.bind (run row27686Orientation.signs 17 0x87939840974084938091847140319810849380739853954391435471437197417031)) = box27686_28_gram663_run0 := by decide +kernel

private theorem box27686_28_gram663_run : box27686_28_gram662_left.bind (run row27686Orientation.signs 17 0x87939840974084938091847140319810849380739853954391435471437197417031) = box27686_28_gram663_run0 :=
  box27686_28_gram663_run0_eq

private def box27686_28_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram663_run0 0 0 1 10 (151987267514819) false).map Grid.toRows)
private def box27686_28_gram663_left : Option (Grid 12) := box27686_28_gram663_leftRows.map Grid.ofRows
private theorem box27686_28_gram663_left_eq : splitChild? row27686Orientation.signs box27686_28_gram663_run0 0 0 1 10 (151987267514819) false = box27686_28_gram663_left := by decide +kernel

private def box27686_28_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram663_run0 0 0 1 10 (151987267514819) true).map Grid.toRows)
private def box27686_28_gram663_right : Option (Grid 12) := box27686_28_gram663_rightRows.map Grid.ofRows
private theorem box27686_28_gram663_right_eq : splitChild? row27686Orientation.signs box27686_28_gram663_run0 0 0 1 10 (151987267514819) true = box27686_28_gram663_right := by decide +kernel

private def box27686_28_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram663_left.bind (run row27686Orientation.signs 11 0x9740908380919873917387a380a3a341a04175a1a471))).map Grid.toRows)
private def box27686_28_gram664_run0 : Option (Grid 12) := box27686_28_gram664_run0Rows.map Grid.ofRows
private theorem box27686_28_gram664_run0_eq : (box27686_28_gram663_left.bind (run row27686Orientation.signs 11 0x9740908380919873917387a380a3a341a04175a1a471)) = box27686_28_gram664_run0 := by decide +kernel

private theorem box27686_28_gram664_run : box27686_28_gram663_left.bind (run row27686Orientation.signs 11 0x9740908380919873917387a380a3a341a04175a1a471) = box27686_28_gram664_run0 :=
  box27686_28_gram664_run0_eq

private def box27686_28_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram664_run0 0 0 3 7 (-20210692644388) false).map Grid.toRows)
private def box27686_28_gram664_left : Option (Grid 12) := box27686_28_gram664_leftRows.map Grid.ofRows
private theorem box27686_28_gram664_left_eq : splitChild? row27686Orientation.signs box27686_28_gram664_run0 0 0 3 7 (-20210692644388) false = box27686_28_gram664_left := by decide +kernel

private def box27686_28_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram664_run0 0 0 3 7 (-20210692644388) true).map Grid.toRows)
private def box27686_28_gram664_right : Option (Grid 12) := box27686_28_gram664_rightRows.map Grid.ofRows
private theorem box27686_28_gram664_right_eq : splitChild? row27686Orientation.signs box27686_28_gram664_run0 0 0 3 7 (-20210692644388) true = box27686_28_gram664_right := by decide +kernel

private def box27686_28_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram664_left.bind (run row27686Orientation.signs 32 0x537252b6b265b573b273b732b3a9a9b8b7a8b375b26587939873b573ba81b781a9409740b398b198b7948793b19397839083987352739173817380735371a041403132709740b39887a375a38793a073a371537143717031))).map Grid.toRows)
private def box27686_28_gram665_run0 : Option (Grid 12) := box27686_28_gram665_run0Rows.map Grid.ofRows
private theorem box27686_28_gram665_run0_eq : (box27686_28_gram664_left.bind (run row27686Orientation.signs 32 0x537252b6b265b573b273b732b3a9a9b8b7a8b375b26587939873b573ba81b781a9409740b398b198b7948793b19397839083987352739173817380735371a041403132709740b39887a375a38793a073a371537143717031)) = box27686_28_gram665_run0 := by decide +kernel

private def box27686_28_gram665_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram665_run0.bind (run row27686Orientation.signs 12 0x537252b6b265b573b273b732b3a9a9b8b7a8b375b2658793))).map Grid.toRows)
private def box27686_28_gram665_run32 : Option (Grid 12) := box27686_28_gram665_run32Rows.map Grid.ofRows
private theorem box27686_28_gram665_run32_eq : (box27686_28_gram665_run0.bind (run row27686Orientation.signs 12 0x537252b6b265b573b273b732b3a9a9b8b7a8b375b2658793)) = box27686_28_gram665_run32 := by decide +kernel

private theorem box27686_28_gram665_run : box27686_28_gram664_left.bind (run row27686Orientation.signs 44 0x537252b6b265b573b273b732b3a9a9b8b7a8b375b26587939873b573ba81b781a9409740b398b198b7948793b19397839083987352739173817380735371a041403132709740b39887a375a38793a073a371537143717031) = box27686_28_gram665_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x537252b6b265b573b273b732b3a9a9b8b7a8b375b26587939873b573ba81b781a9409740b398b198b7948793b19397839083987352739173817380735371a041403132709740b39887a375a38793a073a371537143717031 box27686_28_gram665_run0_eq (box27686_28_gram665_run32_eq)

def box27686_28_gram665 : Tree 12 := .close 44 0x537252b6b265b573b273b732b3a9a9b8b7a8b375b26587939873b573ba81b781a9409740b398b198b7948793b19397839083987352739173817380735371a041403132709740b39887a375a38793a073a371537143717031
private theorem box27686_28_gram665_checked : box27686_28_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram664_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram665_run (by decide +kernel)

private def box27686_28_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram664_right.bind (run row27686Orientation.signs 32 0xba93ba83a983a3b9a3b8b375ba93b793a940b37590a3b573b732a940a9b8b265b573b781b7a8b1988173ba81b398b1988793b193987352739173537132709740b39887a375a398738173a073a37153717031))).map Grid.toRows)
private def box27686_28_gram666_run0 : Option (Grid 12) := box27686_28_gram666_run0Rows.map Grid.ofRows
private theorem box27686_28_gram666_run0_eq : (box27686_28_gram664_right.bind (run row27686Orientation.signs 32 0xba93ba83a983a3b9a3b8b375ba93b793a940b37590a3b573b732a940a9b8b265b573b781b7a8b1988173ba81b398b1988793b193987352739173537132709740b39887a375a398738173a073a37153717031)) = box27686_28_gram666_run0 := by decide +kernel

private def box27686_28_gram666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram666_run0.bind (run row27686Orientation.signs 9 0xba93ba83a983a3b9a3b8b375ba93b793a940))).map Grid.toRows)
private def box27686_28_gram666_run32 : Option (Grid 12) := box27686_28_gram666_run32Rows.map Grid.ofRows
private theorem box27686_28_gram666_run32_eq : (box27686_28_gram666_run0.bind (run row27686Orientation.signs 9 0xba93ba83a983a3b9a3b8b375ba93b793a940)) = box27686_28_gram666_run32 := by decide +kernel

private theorem box27686_28_gram666_run : box27686_28_gram664_right.bind (run row27686Orientation.signs 41 0xba93ba83a983a3b9a3b8b375ba93b793a940b37590a3b573b732a940a9b8b265b573b781b7a8b1988173ba81b398b1988793b193987352739173537132709740b39887a375a398738173a073a37153717031) = box27686_28_gram666_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xba93ba83a983a3b9a3b8b375ba93b793a940b37590a3b573b732a940a9b8b265b573b781b7a8b1988173ba81b398b1988793b193987352739173537132709740b39887a375a398738173a073a37153717031 box27686_28_gram666_run0_eq (box27686_28_gram666_run32_eq)

def box27686_28_gram666 : Tree 12 := .close 41 0xba93ba83a983a3b9a3b8b375ba93b793a940b37590a3b573b732a940a9b8b265b573b781b7a8b1988173ba81b398b1988793b193987352739173537132709740b39887a375a398738173a073a37153717031
private theorem box27686_28_gram666_checked : box27686_28_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram664_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram666_run (by decide +kernel)

def box27686_28_gram664 : Tree 12 := .split 11 0x9740908380919873917387a380a3a341a04175a1a471 3 7 (-20210692644388) box27686_28_gram665 box27686_28_gram666
private theorem box27686_28_gram664_checked : box27686_28_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram663_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram664_run box27686_28_gram664_left_eq box27686_28_gram664_right_eq box27686_28_gram665_checked box27686_28_gram666_checked

private def box27686_28_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram663_right.bind (run row27686Orientation.signs 8 0xba81b1939140b398987387a375a1a371))).map Grid.toRows)
private def box27686_28_gram667_run0 : Option (Grid 12) := box27686_28_gram667_run0Rows.map Grid.ofRows
private theorem box27686_28_gram667_run0_eq : (box27686_28_gram663_right.bind (run row27686Orientation.signs 8 0xba81b1939140b398987387a375a1a371)) = box27686_28_gram667_run0 := by decide +kernel

private theorem box27686_28_gram667_run : box27686_28_gram663_right.bind (run row27686Orientation.signs 8 0xba81b1939140b398987387a375a1a371) = box27686_28_gram667_run0 :=
  box27686_28_gram667_run0_eq

private def box27686_28_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram667_run0 0 0 3 7 (-20210692644388) false).map Grid.toRows)
private def box27686_28_gram667_left : Option (Grid 12) := box27686_28_gram667_leftRows.map Grid.ofRows
private theorem box27686_28_gram667_left_eq : splitChild? row27686Orientation.signs box27686_28_gram667_run0 0 0 3 7 (-20210692644388) false = box27686_28_gram667_left := by decide +kernel

private def box27686_28_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram667_run0 0 0 3 7 (-20210692644388) true).map Grid.toRows)
private def box27686_28_gram667_right : Option (Grid 12) := box27686_28_gram667_rightRows.map Grid.ofRows
private theorem box27686_28_gram667_right_eq : splitChild? row27686Orientation.signs box27686_28_gram667_run0 0 0 3 7 (-20210692644388) true = box27686_28_gram667_right := by decide +kernel

private def box27686_28_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram667_left.bind (run row27686Orientation.signs 25 0x52b6b265b573b781b7a8b2a8b398b1989873a273827352738173ba81537132709740b19887a38793b19398739173a3717031))).map Grid.toRows)
private def box27686_28_gram668_run0 : Option (Grid 12) := box27686_28_gram668_run0Rows.map Grid.ofRows
private theorem box27686_28_gram668_run0_eq : (box27686_28_gram667_left.bind (run row27686Orientation.signs 25 0x52b6b265b573b781b7a8b2a8b398b1989873a273827352738173ba81537132709740b19887a38793b19398739173a3717031)) = box27686_28_gram668_run0 := by decide +kernel

private theorem box27686_28_gram668_run : box27686_28_gram667_left.bind (run row27686Orientation.signs 25 0x52b6b265b573b781b7a8b2a8b398b1989873a273827352738173ba81537132709740b19887a38793b19398739173a3717031) = box27686_28_gram668_run0 :=
  box27686_28_gram668_run0_eq

def box27686_28_gram668 : Tree 12 := .close 25 0x52b6b265b573b781b7a8b2a8b398b1989873a273827352738173ba81537132709740b19887a38793b19398739173a3717031
private theorem box27686_28_gram668_checked : box27686_28_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram667_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram668_run (by decide +kernel)

private def box27686_28_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram667_right.bind (run row27686Orientation.signs 28 0x52b6b573b732b7a8b2a8b398b26587939873b573a27382735273ba81b78132709740b7a8b398b19887a38793b19398739173817353717031))).map Grid.toRows)
private def box27686_28_gram669_run0 : Option (Grid 12) := box27686_28_gram669_run0Rows.map Grid.ofRows
private theorem box27686_28_gram669_run0_eq : (box27686_28_gram667_right.bind (run row27686Orientation.signs 28 0x52b6b573b732b7a8b2a8b398b26587939873b573a27382735273ba81b78132709740b7a8b398b19887a38793b19398739173817353717031)) = box27686_28_gram669_run0 := by decide +kernel

private theorem box27686_28_gram669_run : box27686_28_gram667_right.bind (run row27686Orientation.signs 28 0x52b6b573b732b7a8b2a8b398b26587939873b573a27382735273ba81b78132709740b7a8b398b19887a38793b19398739173817353717031) = box27686_28_gram669_run0 :=
  box27686_28_gram669_run0_eq

def box27686_28_gram669 : Tree 12 := .close 28 0x52b6b573b732b7a8b2a8b398b26587939873b573a27382735273ba81b78132709740b7a8b398b19887a38793b19398739173817353717031
private theorem box27686_28_gram669_checked : box27686_28_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram667_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram669_run (by decide +kernel)

def box27686_28_gram667 : Tree 12 := .split 8 0xba81b1939140b398987387a375a1a371 3 7 (-20210692644388) box27686_28_gram668 box27686_28_gram669
private theorem box27686_28_gram667_checked : box27686_28_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram663_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram667_run box27686_28_gram667_left_eq box27686_28_gram667_right_eq box27686_28_gram668_checked box27686_28_gram669_checked

def box27686_28_gram663 : Tree 12 := .split 17 0x87939840974084938091847140319810849380739853954391435471437197417031 1 10 (151987267514819) box27686_28_gram664 box27686_28_gram667
private theorem box27686_28_gram663_checked : box27686_28_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram662_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram663_run box27686_28_gram663_left_eq box27686_28_gram663_right_eq box27686_28_gram664_checked box27686_28_gram667_checked

private def box27686_28_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram662_right.bind (run row27686Orientation.signs 31 0xb398987387939840974090a380a384938471a04140313270a940984087a380a38493a983a07380739853954387a18571a4715471a3715371437197417031))).map Grid.toRows)
private def box27686_28_gram670_run0 : Option (Grid 12) := box27686_28_gram670_run0Rows.map Grid.ofRows
private theorem box27686_28_gram670_run0_eq : (box27686_28_gram662_right.bind (run row27686Orientation.signs 31 0xb398987387939840974090a380a384938471a04140313270a940984087a380a38493a983a07380739853954387a18571a4715471a3715371437197417031)) = box27686_28_gram670_run0 := by decide +kernel

private theorem box27686_28_gram670_run : box27686_28_gram662_right.bind (run row27686Orientation.signs 31 0xb398987387939840974090a380a384938471a04140313270a940984087a380a38493a983a07380739853954387a18571a4715471a3715371437197417031) = box27686_28_gram670_run0 :=
  box27686_28_gram670_run0_eq

private def box27686_28_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram670_run0 0 0 1 10 (151987267514819) false).map Grid.toRows)
private def box27686_28_gram670_left : Option (Grid 12) := box27686_28_gram670_leftRows.map Grid.ofRows
private theorem box27686_28_gram670_left_eq : splitChild? row27686Orientation.signs box27686_28_gram670_run0 0 0 1 10 (151987267514819) false = box27686_28_gram670_left := by decide +kernel

private def box27686_28_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram670_run0 0 0 1 10 (151987267514819) true).map Grid.toRows)
private def box27686_28_gram670_right : Option (Grid 12) := box27686_28_gram670_rightRows.map Grid.ofRows
private theorem box27686_28_gram670_right_eq : splitChild? row27686Orientation.signs box27686_28_gram670_run0 0 0 1 10 (151987267514819) true = box27686_28_gram670_right := by decide +kernel

private def box27686_28_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram670_left.bind (run row27686Orientation.signs 5 0x60525031527375a1a471))).map Grid.toRows)
private def box27686_28_gram671_run0 : Option (Grid 12) := box27686_28_gram671_run0Rows.map Grid.ofRows
private theorem box27686_28_gram671_run0_eq : (box27686_28_gram670_left.bind (run row27686Orientation.signs 5 0x60525031527375a1a471)) = box27686_28_gram671_run0 := by decide +kernel

private theorem box27686_28_gram671_run : box27686_28_gram670_left.bind (run row27686Orientation.signs 5 0x60525031527375a1a471) = box27686_28_gram671_run0 :=
  box27686_28_gram671_run0_eq

private def box27686_28_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram671_run0 0 0 3 7 (-20210692644388) false).map Grid.toRows)
private def box27686_28_gram671_left : Option (Grid 12) := box27686_28_gram671_leftRows.map Grid.ofRows
private theorem box27686_28_gram671_left_eq : splitChild? row27686Orientation.signs box27686_28_gram671_run0 0 0 3 7 (-20210692644388) false = box27686_28_gram671_left := by decide +kernel

private def box27686_28_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram671_run0 0 0 3 7 (-20210692644388) true).map Grid.toRows)
private def box27686_28_gram671_right : Option (Grid 12) := box27686_28_gram671_rightRows.map Grid.ofRows
private theorem box27686_28_gram671_right_eq : splitChild? row27686Orientation.signs box27686_28_gram671_run0 0 0 3 7 (-20210692644388) true = box27686_28_gram671_right := by decide +kernel

private def box27686_28_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram671_left.bind (run row27686Orientation.signs 32 0x7165617376536352763263b95296b3759673b5737692b73292a0961063b995b6b375b26597a392a390a3b573b792973192a091409610a9b8b7a8b26590a3b573ba81b781b398b19861a5b794b193987391738173a6536352605297315031a94097409140b39890a3879398739573a27352735371a04140313270a9409740632087a375a390a3a073a371537143717031))).map Grid.toRows)
private def box27686_28_gram672_run0 : Option (Grid 12) := box27686_28_gram672_run0Rows.map Grid.ofRows
private theorem box27686_28_gram672_run0_eq : (box27686_28_gram671_left.bind (run row27686Orientation.signs 32 0x7165617376536352763263b95296b3759673b5737692b73292a0961063b995b6b375b26597a392a390a3b573b792973192a091409610a9b8b7a8b26590a3b573ba81b781b398b19861a5b794b193987391738173a6536352605297315031a94097409140b39890a3879398739573a27352735371a04140313270a9409740632087a375a390a3a073a371537143717031)) = box27686_28_gram672_run0 := by decide +kernel

private def box27686_28_gram672_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram672_run0.bind (run row27686Orientation.signs 32 0x7165617376536352763263b95296b3759673b5737692b73292a0961063b995b6b375b26597a392a390a3b573b792973192a091409610a9b8b7a8b26590a3b573ba81b781b398b19861a5b794b1939873))).map Grid.toRows)
private def box27686_28_gram672_run32 : Option (Grid 12) := box27686_28_gram672_run32Rows.map Grid.ofRows
private theorem box27686_28_gram672_run32_eq : (box27686_28_gram672_run0.bind (run row27686Orientation.signs 32 0x7165617376536352763263b95296b3759673b5737692b73292a0961063b995b6b375b26597a392a390a3b573b792973192a091409610a9b8b7a8b26590a3b573ba81b781b398b19861a5b794b1939873)) = box27686_28_gram672_run32 := by decide +kernel

private def box27686_28_gram672_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram672_run32.bind (run row27686Orientation.signs 8 0x7165617376536352763263b95296b375))).map Grid.toRows)
private def box27686_28_gram672_run64 : Option (Grid 12) := box27686_28_gram672_run64Rows.map Grid.ofRows
private theorem box27686_28_gram672_run64_eq : (box27686_28_gram672_run32.bind (run row27686Orientation.signs 8 0x7165617376536352763263b95296b375)) = box27686_28_gram672_run64 := by decide +kernel

private theorem box27686_28_gram672_run : box27686_28_gram671_left.bind (run row27686Orientation.signs 72 0x7165617376536352763263b95296b3759673b5737692b73292a0961063b995b6b375b26597a392a390a3b573b792973192a091409610a9b8b7a8b26590a3b573ba81b781b398b19861a5b794b193987391738173a6536352605297315031a94097409140b39890a3879398739573a27352735371a04140313270a9409740632087a375a390a3a073a371537143717031) = box27686_28_gram672_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x7165617376536352763263b95296b3759673b5737692b73292a0961063b995b6b375b26597a392a390a3b573b792973192a091409610a9b8b7a8b26590a3b573ba81b781b398b19861a5b794b193987391738173a6536352605297315031a94097409140b39890a3879398739573a27352735371a04140313270a9409740632087a375a390a3a073a371537143717031 box27686_28_gram672_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x7165617376536352763263b95296b3759673b5737692b73292a0961063b995b6b375b26597a392a390a3b573b792973192a091409610a9b8b7a8b26590a3b573ba81b781b398b19861a5b794b1939873 box27686_28_gram672_run32_eq (box27686_28_gram672_run64_eq))

def box27686_28_gram672 : Tree 12 := .close 72 0x7165617376536352763263b95296b3759673b5737692b73292a0961063b995b6b375b26597a392a390a3b573b792973192a091409610a9b8b7a8b26590a3b573ba81b781b398b19861a5b794b193987391738173a6536352605297315031a94097409140b39890a3879398739573a27352735371a04140313270a9409740632087a375a390a3a073a371537143717031
private theorem box27686_28_gram672_checked : box27686_28_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram671_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram672_run (by decide +kernel)

private def box27686_28_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram671_right.bind (run row27686Orientation.signs 19 0xb794b7839740b39890a38793987352733270a9409740632087a375a390a3a073a37153717031))).map Grid.toRows)
private def box27686_28_gram673_run0 : Option (Grid 12) := box27686_28_gram673_run0Rows.map Grid.ofRows
private theorem box27686_28_gram673_run0_eq : (box27686_28_gram671_right.bind (run row27686Orientation.signs 19 0xb794b7839740b39890a38793987352733270a9409740632087a375a390a3a073a37153717031)) = box27686_28_gram673_run0 := by decide +kernel

private theorem box27686_28_gram673_run : box27686_28_gram671_right.bind (run row27686Orientation.signs 19 0xb794b7839740b39890a38793987352733270a9409740632087a375a390a3a073a37153717031) = box27686_28_gram673_run0 :=
  box27686_28_gram673_run0_eq

private def box27686_28_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram673_run0 0 0 1 7 (-102052188505407) false).map Grid.toRows)
private def box27686_28_gram673_left : Option (Grid 12) := box27686_28_gram673_leftRows.map Grid.ofRows
private theorem box27686_28_gram673_left_eq : splitChild? row27686Orientation.signs box27686_28_gram673_run0 0 0 1 7 (-102052188505407) false = box27686_28_gram673_left := by decide +kernel

private def box27686_28_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram673_run0 0 0 1 7 (-102052188505407) true).map Grid.toRows)
private def box27686_28_gram673_right : Option (Grid 12) := box27686_28_gram673_rightRows.map Grid.ofRows
private theorem box27686_28_gram673_right_eq : splitChild? row27686Orientation.signs box27686_28_gram673_run0 0 0 1 7 (-102052188505407) true = box27686_28_gram673_right := by decide +kernel

private def box27686_28_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram673_left.bind (run row27686Orientation.signs 32 0x7652763275327691758185b963a996b863b8b39895b65296a675b375b79492a398739673b57391738173b79276926352763285718621632192a0a940974086b9b39861a5b265b79492a390a387939873b5739573a2738273527381732173a653635296715371a05140313270a9409740914061a587a375a390a3a9835273a0735073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram674_run0 : Option (Grid 12) := box27686_28_gram674_run0Rows.map Grid.ofRows
private theorem box27686_28_gram674_run0_eq : (box27686_28_gram673_left.bind (run row27686Orientation.signs 32 0x7652763275327691758185b963a996b863b8b39895b65296a675b375b79492a398739673b57391738173b79276926352763285718621632192a0a940974086b9b39861a5b265b79492a390a387939873b5739573a2738273527381732173a653635296715371a05140313270a9409740914061a587a375a390a3a9835273a0735073a65376539143635275a1a471a3716371537143717031)) = box27686_28_gram674_run0 := by decide +kernel

private def box27686_28_gram674_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram674_run0.bind (run row27686Orientation.signs 32 0x7652763275327691758185b963a996b863b8b39895b65296a675b375b79492a398739673b57391738173b79276926352763285718621632192a0a940974086b9b39861a5b265b79492a390a387939873b5739573a2738273))).map Grid.toRows)
private def box27686_28_gram674_run32 : Option (Grid 12) := box27686_28_gram674_run32Rows.map Grid.ofRows
private theorem box27686_28_gram674_run32_eq : (box27686_28_gram674_run0.bind (run row27686Orientation.signs 32 0x7652763275327691758185b963a996b863b8b39895b65296a675b375b79492a398739673b57391738173b79276926352763285718621632192a0a940974086b9b39861a5b265b79492a390a387939873b5739573a2738273)) = box27686_28_gram674_run32 := by decide +kernel

private def box27686_28_gram674_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram674_run32.bind (run row27686Orientation.signs 12 0x7652763275327691758185b963a996b863b8b39895b65296))).map Grid.toRows)
private def box27686_28_gram674_run64 : Option (Grid 12) := box27686_28_gram674_run64Rows.map Grid.ofRows
private theorem box27686_28_gram674_run64_eq : (box27686_28_gram674_run32.bind (run row27686Orientation.signs 12 0x7652763275327691758185b963a996b863b8b39895b65296)) = box27686_28_gram674_run64 := by decide +kernel

private theorem box27686_28_gram674_run : box27686_28_gram673_left.bind (run row27686Orientation.signs 76 0x7652763275327691758185b963a996b863b8b39895b65296a675b375b79492a398739673b57391738173b79276926352763285718621632192a0a940974086b9b39861a5b265b79492a390a387939873b5739573a2738273527381732173a653635296715371a05140313270a9409740914061a587a375a390a3a9835273a0735073a65376539143635275a1a471a3716371537143717031) = box27686_28_gram674_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x7652763275327691758185b963a996b863b8b39895b65296a675b375b79492a398739673b57391738173b79276926352763285718621632192a0a940974086b9b39861a5b265b79492a390a387939873b5739573a2738273527381732173a653635296715371a05140313270a9409740914061a587a375a390a3a9835273a0735073a65376539143635275a1a471a3716371537143717031 box27686_28_gram674_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x7652763275327691758185b963a996b863b8b39895b65296a675b375b79492a398739673b57391738173b79276926352763285718621632192a0a940974086b9b39861a5b265b79492a390a387939873b5739573a2738273 box27686_28_gram674_run32_eq (box27686_28_gram674_run64_eq))

def box27686_28_gram674 : Tree 12 := .close 76 0x7652763275327691758185b963a996b863b8b39895b65296a675b375b79492a398739673b57391738173b79276926352763285718621632192a0a940974086b9b39861a5b265b79492a390a387939873b5739573a2738273527381732173a653635296715371a05140313270a9409740914061a587a375a390a3a9835273a0735073a65376539143635275a1a471a3716371537143717031
private theorem box27686_28_gram674_checked : box27686_28_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram673_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram674_run (by decide +kernel)

private def box27686_28_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram673_right.bind (run row27686Orientation.signs 32 0xa6b8ba9898b6a695a67598739673957376929562965263527632537196218621632192a0ba90a940974086b961a5b06575a392a390a3b0839873b5739573a273827352738173217380735073a6536352605296715371503140313270a940974061a587a35273a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram675_run0 : Option (Grid 12) := box27686_28_gram675_run0Rows.map Grid.ofRows
private theorem box27686_28_gram675_run0_eq : (box27686_28_gram673_right.bind (run row27686Orientation.signs 32 0xa6b8ba9898b6a695a67598739673957376929562965263527632537196218621632192a0ba90a940974086b961a5b06575a392a390a3b0839873b5739573a273827352738173217380735073a6536352605296715371503140313270a940974061a587a35273a073a65376539143635275a1a471a3716371537143717031)) = box27686_28_gram675_run0 := by decide +kernel

private def box27686_28_gram675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram675_run0.bind (run row27686Orientation.signs 31 0xa6b8ba9898b6a695a67598739673957376929562965263527632537196218621632192a0ba90a940974086b961a5b06575a392a390a3b0839873b5739573))).map Grid.toRows)
private def box27686_28_gram675_run32 : Option (Grid 12) := box27686_28_gram675_run32Rows.map Grid.ofRows
private theorem box27686_28_gram675_run32_eq : (box27686_28_gram675_run0.bind (run row27686Orientation.signs 31 0xa6b8ba9898b6a695a67598739673957376929562965263527632537196218621632192a0ba90a940974086b961a5b06575a392a390a3b0839873b5739573)) = box27686_28_gram675_run32 := by decide +kernel

private theorem box27686_28_gram675_run : box27686_28_gram673_right.bind (run row27686Orientation.signs 63 0xa6b8ba9898b6a695a67598739673957376929562965263527632537196218621632192a0ba90a940974086b961a5b06575a392a390a3b0839873b5739573a273827352738173217380735073a6536352605296715371503140313270a940974061a587a35273a073a65376539143635275a1a471a3716371537143717031) = box27686_28_gram675_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xa6b8ba9898b6a695a67598739673957376929562965263527632537196218621632192a0ba90a940974086b961a5b06575a392a390a3b0839873b5739573a273827352738173217380735073a6536352605296715371503140313270a940974061a587a35273a073a65376539143635275a1a471a3716371537143717031 box27686_28_gram675_run0_eq (box27686_28_gram675_run32_eq)

def box27686_28_gram675 : Tree 12 := .close 63 0xa6b8ba9898b6a695a67598739673957376929562965263527632537196218621632192a0ba90a940974086b961a5b06575a392a390a3b0839873b5739573a273827352738173217380735073a6536352605296715371503140313270a940974061a587a35273a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_28_gram675_checked : box27686_28_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram673_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram675_run (by decide +kernel)

def box27686_28_gram673 : Tree 12 := .split 19 0xb794b7839740b39890a38793987352733270a9409740632087a375a390a3a073a37153717031 1 7 (-102052188505407) box27686_28_gram674 box27686_28_gram675
private theorem box27686_28_gram673_checked : box27686_28_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram671_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram673_run box27686_28_gram673_left_eq box27686_28_gram673_right_eq box27686_28_gram674_checked box27686_28_gram675_checked

def box27686_28_gram671 : Tree 12 := .split 5 0x60525031527375a1a471 3 7 (-20210692644388) box27686_28_gram672 box27686_28_gram673
private theorem box27686_28_gram671_checked : box27686_28_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram670_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram671_run box27686_28_gram671_left_eq box27686_28_gram671_right_eq box27686_28_gram672_checked box27686_28_gram673_checked

private def box27686_28_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram670_right.bind (run row27686Orientation.signs 32 0x9265957492a3a9539753965295b65296b573b7929652b7a895b6b26592a39673b573b7927692ba90a940b265b065b57360a2b792635260529621632196a092a0b7a861a5a675b26592a321a390a3b573a27352732173a65363526052ba81503132a0a9409740b7a890a350a3b193b783b0839573a2735273ba815471537132a06320b39875a3b1939873a2739173605287a15371a03132a0a94097409140b3a887a381a390a3a973a2735273507375a1a471a371a031))).map Grid.toRows)
private def box27686_28_gram676_run0 : Option (Grid 12) := box27686_28_gram676_run0Rows.map Grid.ofRows
private theorem box27686_28_gram676_run0_eq : (box27686_28_gram670_right.bind (run row27686Orientation.signs 32 0x9265957492a3a9539753965295b65296b573b7929652b7a895b6b26592a39673b573b7927692ba90a940b265b065b57360a2b792635260529621632196a092a0b7a861a5a675b26592a321a390a3b573a27352732173a65363526052ba81503132a0a9409740b7a890a350a3b193b783b0839573a2735273ba815471537132a06320b39875a3b1939873a2739173605287a15371a03132a0a94097409140b3a887a381a390a3a973a2735273507375a1a471a371a031)) = box27686_28_gram676_run0 := by decide +kernel

private def box27686_28_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram676_run0.bind (run row27686Orientation.signs 32 0x9265957492a3a9539753965295b65296b573b7929652b7a895b6b26592a39673b573b7927692ba90a940b265b065b57360a2b792635260529621632196a092a0b7a861a5a675b26592a321a390a3b573a27352732173a65363526052ba81503132a0a9409740b7a890a350a3b193b783b0839573a273))).map Grid.toRows)
private def box27686_28_gram676_run32 : Option (Grid 12) := box27686_28_gram676_run32Rows.map Grid.ofRows
private theorem box27686_28_gram676_run32_eq : (box27686_28_gram676_run0.bind (run row27686Orientation.signs 32 0x9265957492a3a9539753965295b65296b573b7929652b7a895b6b26592a39673b573b7927692ba90a940b265b065b57360a2b792635260529621632196a092a0b7a861a5a675b26592a321a390a3b573a27352732173a65363526052ba81503132a0a9409740b7a890a350a3b193b783b0839573a273)) = box27686_28_gram676_run32 := by decide +kernel

private def box27686_28_gram676_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram676_run32.bind (run row27686Orientation.signs 27 0x9265957492a3a9539753965295b65296b573b7929652b7a895b6b26592a39673b573b7927692ba90a940b265b065b57360a2b7926352))).map Grid.toRows)
private def box27686_28_gram676_run64 : Option (Grid 12) := box27686_28_gram676_run64Rows.map Grid.ofRows
private theorem box27686_28_gram676_run64_eq : (box27686_28_gram676_run32.bind (run row27686Orientation.signs 27 0x9265957492a3a9539753965295b65296b573b7929652b7a895b6b26592a39673b573b7927692ba90a940b265b065b57360a2b7926352)) = box27686_28_gram676_run64 := by decide +kernel

private theorem box27686_28_gram676_run : box27686_28_gram670_right.bind (run row27686Orientation.signs 91 0x9265957492a3a9539753965295b65296b573b7929652b7a895b6b26592a39673b573b7927692ba90a940b265b065b57360a2b792635260529621632196a092a0b7a861a5a675b26592a321a390a3b573a27352732173a65363526052ba81503132a0a9409740b7a890a350a3b193b783b0839573a2735273ba815471537132a06320b39875a3b1939873a2739173605287a15371a03132a0a94097409140b3a887a381a390a3a973a2735273507375a1a471a371a031) = box27686_28_gram676_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0x9265957492a3a9539753965295b65296b573b7929652b7a895b6b26592a39673b573b7927692ba90a940b265b065b57360a2b792635260529621632196a092a0b7a861a5a675b26592a321a390a3b573a27352732173a65363526052ba81503132a0a9409740b7a890a350a3b193b783b0839573a2735273ba815471537132a06320b39875a3b1939873a2739173605287a15371a03132a0a94097409140b3a887a381a390a3a973a2735273507375a1a471a371a031 box27686_28_gram676_run0_eq (run_from_eq row27686Orientation.signs 32 27 0x9265957492a3a9539753965295b65296b573b7929652b7a895b6b26592a39673b573b7927692ba90a940b265b065b57360a2b792635260529621632196a092a0b7a861a5a675b26592a321a390a3b573a27352732173a65363526052ba81503132a0a9409740b7a890a350a3b193b783b0839573a273 box27686_28_gram676_run32_eq (box27686_28_gram676_run64_eq))

def box27686_28_gram676 : Tree 12 := .close 91 0x9265957492a3a9539753965295b65296b573b7929652b7a895b6b26592a39673b573b7927692ba90a940b265b065b57360a2b792635260529621632196a092a0b7a861a5a675b26592a321a390a3b573a27352732173a65363526052ba81503132a0a9409740b7a890a350a3b193b783b0839573a2735273ba815471537132a06320b39875a3b1939873a2739173605287a15371a03132a0a94097409140b3a887a381a390a3a973a2735273507375a1a471a371a031
private theorem box27686_28_gram676_checked : box27686_28_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram670_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram676_run (by decide +kernel)

def box27686_28_gram670 : Tree 12 := .split 31 0xb398987387939840974090a380a384938471a04140313270a940984087a380a38493a983a07380739853954387a18571a4715471a3715371437197417031 1 10 (151987267514819) box27686_28_gram671 box27686_28_gram676
private theorem box27686_28_gram670_checked : box27686_28_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram662_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram670_run box27686_28_gram670_left_eq box27686_28_gram670_right_eq box27686_28_gram671_checked box27686_28_gram676_checked

def box27686_28_gram662 : Tree 12 := .split 3 0x87a375a3a371 1 7 (-107688636678230) box27686_28_gram663 box27686_28_gram670
theorem box27686_28_gram662_checked : box27686_28_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram661_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram662_run box27686_28_gram662_left_eq box27686_28_gram662_right_eq box27686_28_gram663_checked box27686_28_gram670_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
