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
private def box27686_9_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram250_right.bind (run row27686Orientation.signs 3 0x43a7a471a351))).map Grid.toRows)
private def box27686_9_gram330_run0 : Option (Grid 12) := box27686_9_gram330_run0Rows.map Grid.ofRows
private theorem box27686_9_gram330_run0_eq : (box27686_9_gram250_right.bind (run row27686Orientation.signs 3 0x43a7a471a351)) = box27686_9_gram330_run0 := by decide +kernel

private theorem box27686_9_gram330_run : box27686_9_gram250_right.bind (run row27686Orientation.signs 3 0x43a7a471a351) = box27686_9_gram330_run0 :=
  box27686_9_gram330_run0_eq

private def box27686_9_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram330_run0 0 0 3 7 (-11003575320874) false).map Grid.toRows)
private def box27686_9_gram330_left : Option (Grid 12) := box27686_9_gram330_leftRows.map Grid.ofRows
private theorem box27686_9_gram330_left_eq : splitChild? row27686Orientation.signs box27686_9_gram330_run0 0 0 3 7 (-11003575320874) false = box27686_9_gram330_left := by decide +kernel

private def box27686_9_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram330_run0 0 0 3 7 (-11003575320874) true).map Grid.toRows)
private def box27686_9_gram330_right : Option (Grid 12) := box27686_9_gram330_rightRows.map Grid.ofRows
private theorem box27686_9_gram330_right_eq : splitChild? row27686Orientation.signs box27686_9_gram330_run0 0 0 3 7 (-11003575320874) true = box27686_9_gram330_right := by decide +kernel

private def box27686_9_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram330_left.bind (run row27686Orientation.signs 7 0x9831953192309143437175a371a3))).map Grid.toRows)
private def box27686_9_gram331_run0 : Option (Grid 12) := box27686_9_gram331_run0Rows.map Grid.ofRows
private theorem box27686_9_gram331_run0_eq : (box27686_9_gram330_left.bind (run row27686Orientation.signs 7 0x9831953192309143437175a371a3)) = box27686_9_gram331_run0 := by decide +kernel

private theorem box27686_9_gram331_run : box27686_9_gram330_left.bind (run row27686Orientation.signs 7 0x9831953192309143437175a371a3) = box27686_9_gram331_run0 :=
  box27686_9_gram331_run0_eq

private def box27686_9_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram331_run0 0 0 1 10 (176385797436859) false).map Grid.toRows)
private def box27686_9_gram331_left : Option (Grid 12) := box27686_9_gram331_leftRows.map Grid.ofRows
private theorem box27686_9_gram331_left_eq : splitChild? row27686Orientation.signs box27686_9_gram331_run0 0 0 1 10 (176385797436859) false = box27686_9_gram331_left := by decide +kernel

private def box27686_9_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram331_run0 0 0 1 10 (176385797436859) true).map Grid.toRows)
private def box27686_9_gram331_right : Option (Grid 12) := box27686_9_gram331_rightRows.map Grid.ofRows
private theorem box27686_9_gram331_right_eq : splitChild? row27686Orientation.signs box27686_9_gram331_run0 0 0 1 10 (176385797436859) true = box27686_9_gram331_right := by decide +kernel

private def box27686_9_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram331_left.bind (run row27686Orientation.signs 7 0x84a787a387a175a1a471a341a031))).map Grid.toRows)
private def box27686_9_gram332_run0 : Option (Grid 12) := box27686_9_gram332_run0Rows.map Grid.ofRows
private theorem box27686_9_gram332_run0_eq : (box27686_9_gram331_left.bind (run row27686Orientation.signs 7 0x84a787a387a175a1a471a341a031)) = box27686_9_gram332_run0 := by decide +kernel

private theorem box27686_9_gram332_run : box27686_9_gram331_left.bind (run row27686Orientation.signs 7 0x84a787a387a175a1a471a341a031) = box27686_9_gram332_run0 :=
  box27686_9_gram332_run0_eq

private def box27686_9_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram332_run0 0 0 1 7 (-94639419039404) false).map Grid.toRows)
private def box27686_9_gram332_left : Option (Grid 12) := box27686_9_gram332_leftRows.map Grid.ofRows
private theorem box27686_9_gram332_left_eq : splitChild? row27686Orientation.signs box27686_9_gram332_run0 0 0 1 7 (-94639419039404) false = box27686_9_gram332_left := by decide +kernel

private def box27686_9_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram332_run0 0 0 1 7 (-94639419039404) true).map Grid.toRows)
private def box27686_9_gram332_right : Option (Grid 12) := box27686_9_gram332_rightRows.map Grid.ofRows
private theorem box27686_9_gram332_right_eq : splitChild? row27686Orientation.signs box27686_9_gram332_run0 0 0 1 7 (-94639419039404) true = box27686_9_gram332_right := by decide +kernel

private def box27686_9_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram332_left.bind (run row27686Orientation.signs 18 0x97319740914070314031984087a380a38493807375a18471a37153714371974173417031))).map Grid.toRows)
private def box27686_9_gram333_run0 : Option (Grid 12) := box27686_9_gram333_run0Rows.map Grid.ofRows
private theorem box27686_9_gram333_run0_eq : (box27686_9_gram332_left.bind (run row27686Orientation.signs 18 0x97319740914070314031984087a380a38493807375a18471a37153714371974173417031)) = box27686_9_gram333_run0 := by decide +kernel

private theorem box27686_9_gram333_run : box27686_9_gram332_left.bind (run row27686Orientation.signs 18 0x97319740914070314031984087a380a38493807375a18471a37153714371974173417031) = box27686_9_gram333_run0 :=
  box27686_9_gram333_run0_eq

private def box27686_9_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram333_run0 0 0 3 7 (-21611115752643) false).map Grid.toRows)
private def box27686_9_gram333_left : Option (Grid 12) := box27686_9_gram333_leftRows.map Grid.ofRows
private theorem box27686_9_gram333_left_eq : splitChild? row27686Orientation.signs box27686_9_gram333_run0 0 0 3 7 (-21611115752643) false = box27686_9_gram333_left := by decide +kernel

private def box27686_9_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram333_run0 0 0 3 7 (-21611115752643) true).map Grid.toRows)
private def box27686_9_gram333_right : Option (Grid 12) := box27686_9_gram333_rightRows.map Grid.ofRows
private theorem box27686_9_gram333_right_eq : splitChild? row27686Orientation.signs box27686_9_gram333_run0 0 0 3 7 (-21611115752643) true = box27686_9_gram333_right := by decide +kernel

private def box27686_9_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram333_left.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a2735273b398b794b783978398733270974087a38793a3717031))).map Grid.toRows)
private def box27686_9_gram334_run0 : Option (Grid 12) := box27686_9_gram334_run0Rows.map Grid.ofRows
private theorem box27686_9_gram334_run0_eq : (box27686_9_gram333_left.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a2735273b398b794b783978398733270974087a38793a3717031)) = box27686_9_gram334_run0 := by decide +kernel

private theorem box27686_9_gram334_run : box27686_9_gram333_left.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a2735273b398b794b783978398733270974087a38793a3717031) = box27686_9_gram334_run0 :=
  box27686_9_gram334_run0_eq

def box27686_9_gram334 : Tree 12 := .close 16 0x52b6b2a3b573a2735273b398b794b783978398733270974087a38793a3717031
private theorem box27686_9_gram334_checked : box27686_9_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram333_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram334_run (by decide +kernel)

private def box27686_9_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram333_right.bind (run row27686Orientation.signs 22 0x52b6b2a3b573a2735273ba81b781b7a8b398b1988793b193ba839873917332709740b39887a39873a3717031))).map Grid.toRows)
private def box27686_9_gram335_run0 : Option (Grid 12) := box27686_9_gram335_run0Rows.map Grid.ofRows
private theorem box27686_9_gram335_run0_eq : (box27686_9_gram333_right.bind (run row27686Orientation.signs 22 0x52b6b2a3b573a2735273ba81b781b7a8b398b1988793b193ba839873917332709740b39887a39873a3717031)) = box27686_9_gram335_run0 := by decide +kernel

private theorem box27686_9_gram335_run : box27686_9_gram333_right.bind (run row27686Orientation.signs 22 0x52b6b2a3b573a2735273ba81b781b7a8b398b1988793b193ba839873917332709740b39887a39873a3717031) = box27686_9_gram335_run0 :=
  box27686_9_gram335_run0_eq

def box27686_9_gram335 : Tree 12 := .close 22 0x52b6b2a3b573a2735273ba81b781b7a8b398b1988793b193ba839873917332709740b39887a39873a3717031
private theorem box27686_9_gram335_checked : box27686_9_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram333_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram335_run (by decide +kernel)

def box27686_9_gram333 : Tree 12 := .split 18 0x97319740914070314031984087a380a38493807375a18471a37153714371974173417031 3 7 (-21611115752643) box27686_9_gram334 box27686_9_gram335
private theorem box27686_9_gram333_checked : box27686_9_gram333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram332_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram333_run box27686_9_gram333_left_eq box27686_9_gram333_right_eq box27686_9_gram334_checked box27686_9_gram335_checked

private def box27686_9_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram332_right.bind (run row27686Orientation.signs 32 0x86b961a5827352732173a653635296a032a0a67592a360527632a2735273635232a0a940984090a3a273527332a0a9409740632090a38493a2736052974192a032a0a9409840914080a350a3a2735273a073807387a18471a031703150314031327087a375a381a39143a471a3715371437173417031))).map Grid.toRows)
private def box27686_9_gram336_run0 : Option (Grid 12) := box27686_9_gram336_run0Rows.map Grid.ofRows
private theorem box27686_9_gram336_run0_eq : (box27686_9_gram332_right.bind (run row27686Orientation.signs 32 0x86b961a5827352732173a653635296a032a0a67592a360527632a2735273635232a0a940984090a3a273527332a0a9409740632090a38493a2736052974192a032a0a9409840914080a350a3a2735273a073807387a18471a031703150314031327087a375a381a39143a471a3715371437173417031)) = box27686_9_gram336_run0 := by decide +kernel

private def box27686_9_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram336_run0.bind (run row27686Orientation.signs 27 0x86b961a5827352732173a653635296a032a0a67592a360527632a2735273635232a0a940984090a3a273527332a0a9409740632090a3))).map Grid.toRows)
private def box27686_9_gram336_run32 : Option (Grid 12) := box27686_9_gram336_run32Rows.map Grid.ofRows
private theorem box27686_9_gram336_run32_eq : (box27686_9_gram336_run0.bind (run row27686Orientation.signs 27 0x86b961a5827352732173a653635296a032a0a67592a360527632a2735273635232a0a940984090a3a273527332a0a9409740632090a3)) = box27686_9_gram336_run32 := by decide +kernel

private theorem box27686_9_gram336_run : box27686_9_gram332_right.bind (run row27686Orientation.signs 59 0x86b961a5827352732173a653635296a032a0a67592a360527632a2735273635232a0a940984090a3a273527332a0a9409740632090a38493a2736052974192a032a0a9409840914080a350a3a2735273a073807387a18471a031703150314031327087a375a381a39143a471a3715371437173417031) = box27686_9_gram336_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x86b961a5827352732173a653635296a032a0a67592a360527632a2735273635232a0a940984090a3a273527332a0a9409740632090a38493a2736052974192a032a0a9409840914080a350a3a2735273a073807387a18471a031703150314031327087a375a381a39143a471a3715371437173417031 box27686_9_gram336_run0_eq (box27686_9_gram336_run32_eq)

private def box27686_9_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram336_run32 0 0 3 7 (-22377994713336) false).map Grid.toRows)
private def box27686_9_gram336_left : Option (Grid 12) := box27686_9_gram336_leftRows.map Grid.ofRows
private theorem box27686_9_gram336_left_eq : splitChild? row27686Orientation.signs box27686_9_gram336_run32 0 0 3 7 (-22377994713336) false = box27686_9_gram336_left := by decide +kernel

private def box27686_9_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram336_run32 0 0 3 7 (-22377994713336) true).map Grid.toRows)
private def box27686_9_gram336_right : Option (Grid 12) := box27686_9_gram336_rightRows.map Grid.ofRows
private theorem box27686_9_gram336_right_eq : splitChild? row27686Orientation.signs box27686_9_gram336_run32 0 0 3 7 (-22377994713336) true = box27686_9_gram336_right := by decide +kernel

private def box27686_9_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram336_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_9_gram337_run0 : Option (Grid 12) := box27686_9_gram337_run0Rows.map Grid.ofRows
private theorem box27686_9_gram337_run0_eq : (box27686_9_gram336_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_9_gram337_run0 := by decide +kernel

private theorem box27686_9_gram337_run : box27686_9_gram336_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_9_gram337_run0 :=
  box27686_9_gram337_run0_eq

def box27686_9_gram337 : Tree 12 := .close 2 0x31744371
private theorem box27686_9_gram337_checked : box27686_9_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram336_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram337_run (by decide +kernel)

private def box27686_9_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram336_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696a563a5a69398739573637295626352862196a092a032a0a690a940974086b996b861a5a67587a375a392a352a390a39873a27382735273a17381732173a073a653769263526052a371703186212130))).map Grid.toRows)
private def box27686_9_gram338_run0 : Option (Grid 12) := box27686_9_gram338_run0Rows.map Grid.ofRows
private theorem box27686_9_gram338_run0_eq : (box27686_9_gram336_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696a563a5a69398739573637295626352862196a092a032a0a690a940974086b996b861a5a67587a375a392a352a390a39873a27382735273a17381732173a073a653769263526052a371703186212130)) = box27686_9_gram338_run0 := by decide +kernel

private def box27686_9_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram338_run0.bind (run row27686Orientation.signs 11 0x63b8b39898b696a563a5a69398739573637295626352))).map Grid.toRows)
private def box27686_9_gram338_run32 : Option (Grid 12) := box27686_9_gram338_run32Rows.map Grid.ofRows
private theorem box27686_9_gram338_run32_eq : (box27686_9_gram338_run0.bind (run row27686Orientation.signs 11 0x63b8b39898b696a563a5a69398739573637295626352)) = box27686_9_gram338_run32 := by decide +kernel

private theorem box27686_9_gram338_run : box27686_9_gram336_right.bind (run row27686Orientation.signs 43 0x63b8b39898b696a563a5a69398739573637295626352862196a092a032a0a690a940974086b996b861a5a67587a375a392a352a390a39873a27382735273a17381732173a073a653769263526052a371703186212130) = box27686_9_gram338_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b8b39898b696a563a5a69398739573637295626352862196a092a032a0a690a940974086b996b861a5a67587a375a392a352a390a39873a27382735273a17381732173a073a653769263526052a371703186212130 box27686_9_gram338_run0_eq (box27686_9_gram338_run32_eq)

def box27686_9_gram338 : Tree 12 := .close 43 0x63b8b39898b696a563a5a69398739573637295626352862196a092a032a0a690a940974086b996b861a5a67587a375a392a352a390a39873a27382735273a17381732173a073a653769263526052a371703186212130
private theorem box27686_9_gram338_checked : box27686_9_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram336_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram338_run (by decide +kernel)

def box27686_9_gram336 : Tree 12 := .split 59 0x86b961a5827352732173a653635296a032a0a67592a360527632a2735273635232a0a940984090a3a273527332a0a9409740632090a38493a2736052974192a032a0a9409840914080a350a3a2735273a073807387a18471a031703150314031327087a375a381a39143a471a3715371437173417031 3 7 (-22377994713336) box27686_9_gram337 box27686_9_gram338
private theorem box27686_9_gram336_checked : box27686_9_gram336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram332_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram336_run box27686_9_gram336_left_eq box27686_9_gram336_right_eq box27686_9_gram337_checked box27686_9_gram338_checked

def box27686_9_gram332 : Tree 12 := .split 7 0x84a787a387a175a1a471a341a031 1 7 (-94639419039404) box27686_9_gram333 box27686_9_gram336
private theorem box27686_9_gram332_checked : box27686_9_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram331_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram332_run box27686_9_gram332_left_eq box27686_9_gram332_right_eq box27686_9_gram333_checked box27686_9_gram336_checked

private def box27686_9_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram331_right.bind (run row27686Orientation.signs 1 0x73a1))).map Grid.toRows)
private def box27686_9_gram339_run0 : Option (Grid 12) := box27686_9_gram339_run0Rows.map Grid.ofRows
private theorem box27686_9_gram339_run0_eq : (box27686_9_gram331_right.bind (run row27686Orientation.signs 1 0x73a1)) = box27686_9_gram339_run0 := by decide +kernel

private theorem box27686_9_gram339_run : box27686_9_gram331_right.bind (run row27686Orientation.signs 1 0x73a1) = box27686_9_gram339_run0 :=
  box27686_9_gram339_run0_eq

def box27686_9_gram339 : Tree 12 := .close 1 0x73a1
private theorem box27686_9_gram339_checked : box27686_9_gram339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram331_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram339_run (by decide +kernel)

def box27686_9_gram331 : Tree 12 := .split 7 0x9831953192309143437175a371a3 1 10 (176385797436859) box27686_9_gram332 box27686_9_gram339
private theorem box27686_9_gram331_checked : box27686_9_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram330_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram331_run box27686_9_gram331_left_eq box27686_9_gram331_right_eq box27686_9_gram332_checked box27686_9_gram339_checked

private def box27686_9_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram330_right.bind (run row27686Orientation.signs 4 0x9541547175a3a931))).map Grid.toRows)
private def box27686_9_gram340_run0 : Option (Grid 12) := box27686_9_gram340_run0Rows.map Grid.ofRows
private theorem box27686_9_gram340_run0_eq : (box27686_9_gram330_right.bind (run row27686Orientation.signs 4 0x9541547175a3a931)) = box27686_9_gram340_run0 := by decide +kernel

private theorem box27686_9_gram340_run : box27686_9_gram330_right.bind (run row27686Orientation.signs 4 0x9541547175a3a931) = box27686_9_gram340_run0 :=
  box27686_9_gram340_run0_eq

private def box27686_9_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram340_run0 0 0 1 7 (-88640651402745) false).map Grid.toRows)
private def box27686_9_gram340_left : Option (Grid 12) := box27686_9_gram340_leftRows.map Grid.ofRows
private theorem box27686_9_gram340_left_eq : splitChild? row27686Orientation.signs box27686_9_gram340_run0 0 0 1 7 (-88640651402745) false = box27686_9_gram340_left := by decide +kernel

private def box27686_9_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram340_run0 0 0 1 7 (-88640651402745) true).map Grid.toRows)
private def box27686_9_gram340_right : Option (Grid 12) := box27686_9_gram340_rightRows.map Grid.ofRows
private theorem box27686_9_gram340_right_eq : splitChild? row27686Orientation.signs box27686_9_gram340_run0 0 0 1 7 (-88640651402745) true = box27686_9_gram340_right := by decide +kernel

private def box27686_9_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram340_left.bind (run row27686Orientation.signs 6 0xa47150419230a17354714371))).map Grid.toRows)
private def box27686_9_gram341_run0 : Option (Grid 12) := box27686_9_gram341_run0Rows.map Grid.ofRows
private theorem box27686_9_gram341_run0_eq : (box27686_9_gram340_left.bind (run row27686Orientation.signs 6 0xa47150419230a17354714371)) = box27686_9_gram341_run0 := by decide +kernel

private theorem box27686_9_gram341_run : box27686_9_gram340_left.bind (run row27686Orientation.signs 6 0xa47150419230a17354714371) = box27686_9_gram341_run0 :=
  box27686_9_gram341_run0_eq

private def box27686_9_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram341_run0 0 0 1 10 (177530639131422) false).map Grid.toRows)
private def box27686_9_gram341_left : Option (Grid 12) := box27686_9_gram341_leftRows.map Grid.ofRows
private theorem box27686_9_gram341_left_eq : splitChild? row27686Orientation.signs box27686_9_gram341_run0 0 0 1 10 (177530639131422) false = box27686_9_gram341_left := by decide +kernel

private def box27686_9_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram341_run0 0 0 1 10 (177530639131422) true).map Grid.toRows)
private def box27686_9_gram341_right : Option (Grid 12) := box27686_9_gram341_rightRows.map Grid.ofRows
private theorem box27686_9_gram341_right_eq : splitChild? row27686Orientation.signs box27686_9_gram341_run0 0 0 1 10 (177530639131422) true = box27686_9_gram341_right := by decide +kernel

private def box27686_9_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram341_left.bind (run row27686Orientation.signs 9 0x98a3a940a03184a787a387a1a471a051a341))).map Grid.toRows)
private def box27686_9_gram342_run0 : Option (Grid 12) := box27686_9_gram342_run0Rows.map Grid.ofRows
private theorem box27686_9_gram342_run0_eq : (box27686_9_gram341_left.bind (run row27686Orientation.signs 9 0x98a3a940a03184a787a387a1a471a051a341)) = box27686_9_gram342_run0 := by decide +kernel

private theorem box27686_9_gram342_run : box27686_9_gram341_left.bind (run row27686Orientation.signs 9 0x98a3a940a03184a787a387a1a471a051a341) = box27686_9_gram342_run0 :=
  box27686_9_gram342_run0_eq

private def box27686_9_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram342_run0 0 0 3 7 (1031904567684) false).map Grid.toRows)
private def box27686_9_gram342_left : Option (Grid 12) := box27686_9_gram342_leftRows.map Grid.ofRows
private theorem box27686_9_gram342_left_eq : splitChild? row27686Orientation.signs box27686_9_gram342_run0 0 0 3 7 (1031904567684) false = box27686_9_gram342_left := by decide +kernel

private def box27686_9_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram342_run0 0 0 3 7 (1031904567684) true).map Grid.toRows)
private def box27686_9_gram342_right : Option (Grid 12) := box27686_9_gram342_rightRows.map Grid.ofRows
private theorem box27686_9_gram342_right_eq : splitChild? row27686Orientation.signs box27686_9_gram342_run0 0 0 3 7 (1031904567684) true = box27686_9_gram342_right := by decide +kernel

private def box27686_9_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram342_left.bind (run row27686Orientation.signs 17 0xa940984080a3a03184938471a34140313270984087a38493a0738073914343717031))).map Grid.toRows)
private def box27686_9_gram343_run0 : Option (Grid 12) := box27686_9_gram343_run0Rows.map Grid.ofRows
private theorem box27686_9_gram343_run0_eq : (box27686_9_gram342_left.bind (run row27686Orientation.signs 17 0xa940984080a3a03184938471a34140313270984087a38493a0738073914343717031)) = box27686_9_gram343_run0 := by decide +kernel

private theorem box27686_9_gram343_run : box27686_9_gram342_left.bind (run row27686Orientation.signs 17 0xa940984080a3a03184938471a34140313270984087a38493a0738073914343717031) = box27686_9_gram343_run0 :=
  box27686_9_gram343_run0_eq

private def box27686_9_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram343_run0 0 0 1 7 (-100340092529788) false).map Grid.toRows)
private def box27686_9_gram343_left : Option (Grid 12) := box27686_9_gram343_leftRows.map Grid.ofRows
private theorem box27686_9_gram343_left_eq : splitChild? row27686Orientation.signs box27686_9_gram343_run0 0 0 1 7 (-100340092529788) false = box27686_9_gram343_left := by decide +kernel

private def box27686_9_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram343_run0 0 0 1 7 (-100340092529788) true).map Grid.toRows)
private def box27686_9_gram343_right : Option (Grid 12) := box27686_9_gram343_rightRows.map Grid.ofRows
private theorem box27686_9_gram343_right_eq : splitChild? row27686Orientation.signs box27686_9_gram343_run0 0 0 1 7 (-100340092529788) true = box27686_9_gram343_right := by decide +kernel

private def box27686_9_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram343_left.bind (run row27686Orientation.signs 32 0xb265b573b253b562b3525371b7a8b39852b6b26575a3b2a3ba83b7839873b573527353719740b398b79475a3b783978390839873a273807353718741804140313270974087a390a38493a983a07375a1a371437197417031))).map Grid.toRows)
private def box27686_9_gram344_run0 : Option (Grid 12) := box27686_9_gram344_run0Rows.map Grid.ofRows
private theorem box27686_9_gram344_run0_eq : (box27686_9_gram343_left.bind (run row27686Orientation.signs 32 0xb265b573b253b562b3525371b7a8b39852b6b26575a3b2a3ba83b7839873b573527353719740b398b79475a3b783978390839873a273807353718741804140313270974087a390a38493a983a07375a1a371437197417031)) = box27686_9_gram344_run0 := by decide +kernel

private def box27686_9_gram344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram344_run0.bind (run row27686Orientation.signs 12 0xb265b573b253b562b3525371b7a8b39852b6b26575a3b2a3))).map Grid.toRows)
private def box27686_9_gram344_run32 : Option (Grid 12) := box27686_9_gram344_run32Rows.map Grid.ofRows
private theorem box27686_9_gram344_run32_eq : (box27686_9_gram344_run0.bind (run row27686Orientation.signs 12 0xb265b573b253b562b3525371b7a8b39852b6b26575a3b2a3)) = box27686_9_gram344_run32 := by decide +kernel

private theorem box27686_9_gram344_run : box27686_9_gram343_left.bind (run row27686Orientation.signs 44 0xb265b573b253b562b3525371b7a8b39852b6b26575a3b2a3ba83b7839873b573527353719740b398b79475a3b783978390839873a273807353718741804140313270974087a390a38493a983a07375a1a371437197417031) = box27686_9_gram344_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xb265b573b253b562b3525371b7a8b39852b6b26575a3b2a3ba83b7839873b573527353719740b398b79475a3b783978390839873a273807353718741804140313270974087a390a38493a983a07375a1a371437197417031 box27686_9_gram344_run0_eq (box27686_9_gram344_run32_eq)

def box27686_9_gram344 : Tree 12 := .close 44 0xb265b573b253b562b3525371b7a8b39852b6b26575a3b2a3ba83b7839873b573527353719740b398b79475a3b783978390839873a273807353718741804140313270974087a390a38493a983a07375a1a371437197417031
private theorem box27686_9_gram344_checked : box27686_9_gram344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram343_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram344_run (by decide +kernel)

private def box27686_9_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram343_right.bind (run row27686Orientation.signs 32 0x76535362763263b996b8b375b792862196a092a032a0b39861a5a675b26575a392a390a39873b573a2738273527381732173a6536352605282a15371a051503132a09740b398b79475a390a38793b7839783a9739873a27352732173637253718741a03132a0974087a375a38493a983a273a073a3715371437197417031))).map Grid.toRows)
private def box27686_9_gram345_run0 : Option (Grid 12) := box27686_9_gram345_run0Rows.map Grid.ofRows
private theorem box27686_9_gram345_run0_eq : (box27686_9_gram343_right.bind (run row27686Orientation.signs 32 0x76535362763263b996b8b375b792862196a092a032a0b39861a5a675b26575a392a390a39873b573a2738273527381732173a6536352605282a15371a051503132a09740b398b79475a390a38793b7839783a9739873a27352732173637253718741a03132a0974087a375a38493a983a273a073a3715371437197417031)) = box27686_9_gram345_run0 := by decide +kernel

private def box27686_9_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram345_run0.bind (run row27686Orientation.signs 31 0x76535362763263b996b8b375b792862196a092a032a0b39861a5a675b26575a392a390a39873b573a2738273527381732173a6536352605282a15371a051))).map Grid.toRows)
private def box27686_9_gram345_run32 : Option (Grid 12) := box27686_9_gram345_run32Rows.map Grid.ofRows
private theorem box27686_9_gram345_run32_eq : (box27686_9_gram345_run0.bind (run row27686Orientation.signs 31 0x76535362763263b996b8b375b792862196a092a032a0b39861a5a675b26575a392a390a39873b573a2738273527381732173a6536352605282a15371a051)) = box27686_9_gram345_run32 := by decide +kernel

private theorem box27686_9_gram345_run : box27686_9_gram343_right.bind (run row27686Orientation.signs 63 0x76535362763263b996b8b375b792862196a092a032a0b39861a5a675b26575a392a390a39873b573a2738273527381732173a6536352605282a15371a051503132a09740b398b79475a390a38793b7839783a9739873a27352732173637253718741a03132a0974087a375a38493a983a273a073a3715371437197417031) = box27686_9_gram345_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x76535362763263b996b8b375b792862196a092a032a0b39861a5a675b26575a392a390a39873b573a2738273527381732173a6536352605282a15371a051503132a09740b398b79475a390a38793b7839783a9739873a27352732173637253718741a03132a0974087a375a38493a983a273a073a3715371437197417031 box27686_9_gram345_run0_eq (box27686_9_gram345_run32_eq)

def box27686_9_gram345 : Tree 12 := .close 63 0x76535362763263b996b8b375b792862196a092a032a0b39861a5a675b26575a392a390a39873b573a2738273527381732173a6536352605282a15371a051503132a09740b398b79475a390a38793b7839783a9739873a27352732173637253718741a03132a0974087a375a38493a983a273a073a3715371437197417031
private theorem box27686_9_gram345_checked : box27686_9_gram345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram343_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram345_run (by decide +kernel)

def box27686_9_gram343 : Tree 12 := .split 17 0xa940984080a3a03184938471a34140313270984087a38493a0738073914343717031 1 7 (-100340092529788) box27686_9_gram344 box27686_9_gram345
private theorem box27686_9_gram343_checked : box27686_9_gram343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram342_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram343_run box27686_9_gram343_left_eq box27686_9_gram343_right_eq box27686_9_gram344_checked box27686_9_gram345_checked

private def box27686_9_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram342_right.bind (run row27686Orientation.signs 1 0x97a3))).map Grid.toRows)
private def box27686_9_gram346_run0 : Option (Grid 12) := box27686_9_gram346_run0Rows.map Grid.ofRows
private theorem box27686_9_gram346_run0_eq : (box27686_9_gram342_right.bind (run row27686Orientation.signs 1 0x97a3)) = box27686_9_gram346_run0 := by decide +kernel

private theorem box27686_9_gram346_run : box27686_9_gram342_right.bind (run row27686Orientation.signs 1 0x97a3) = box27686_9_gram346_run0 :=
  box27686_9_gram346_run0_eq

private def box27686_9_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram346_run0 0 0 1 7 (-100340092529788) false).map Grid.toRows)
private def box27686_9_gram346_left : Option (Grid 12) := box27686_9_gram346_leftRows.map Grid.ofRows
private theorem box27686_9_gram346_left_eq : splitChild? row27686Orientation.signs box27686_9_gram346_run0 0 0 1 7 (-100340092529788) false = box27686_9_gram346_left := by decide +kernel

private def box27686_9_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram346_run0 0 0 1 7 (-100340092529788) true).map Grid.toRows)
private def box27686_9_gram346_right : Option (Grid 12) := box27686_9_gram346_rightRows.map Grid.ofRows
private theorem box27686_9_gram346_right_eq : splitChild? row27686Orientation.signs box27686_9_gram346_run0 0 0 1 7 (-100340092529788) true = box27686_9_gram346_right := by decide +kernel

private def box27686_9_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram346_left.bind (run row27686Orientation.signs 32 0x52b6b573b792b56292a0a940b7a8b2a852b6b265b2a3b5738273ba32b7a8b398b375b2658793ba83b7839873b57352739740b398b79475a38793b7839783987390735371a05150319740b39887a375a392a38793a98397839873a27390735371a34140313270a9409840974087a38493807375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_9_gram347_run0 : Option (Grid 12) := box27686_9_gram347_run0Rows.map Grid.ofRows
private theorem box27686_9_gram347_run0_eq : (box27686_9_gram346_left.bind (run row27686Orientation.signs 32 0x52b6b573b792b56292a0a940b7a8b2a852b6b265b2a3b5738273ba32b7a8b398b375b2658793ba83b7839873b57352739740b398b79475a38793b7839783987390735371a05150319740b39887a375a392a38793a98397839873a27390735371a34140313270a9409840974087a38493807375a1a4718471a37143717031)) = box27686_9_gram347_run0 := by decide +kernel

private def box27686_9_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram347_run0.bind (run row27686Orientation.signs 31 0x52b6b573b792b56292a0a940b7a8b2a852b6b265b2a3b5738273ba32b7a8b398b375b2658793ba83b7839873b57352739740b398b79475a38793b7839783))).map Grid.toRows)
private def box27686_9_gram347_run32 : Option (Grid 12) := box27686_9_gram347_run32Rows.map Grid.ofRows
private theorem box27686_9_gram347_run32_eq : (box27686_9_gram347_run0.bind (run row27686Orientation.signs 31 0x52b6b573b792b56292a0a940b7a8b2a852b6b265b2a3b5738273ba32b7a8b398b375b2658793ba83b7839873b57352739740b398b79475a38793b7839783)) = box27686_9_gram347_run32 := by decide +kernel

private theorem box27686_9_gram347_run : box27686_9_gram346_left.bind (run row27686Orientation.signs 63 0x52b6b573b792b56292a0a940b7a8b2a852b6b265b2a3b5738273ba32b7a8b398b375b2658793ba83b7839873b57352739740b398b79475a38793b7839783987390735371a05150319740b39887a375a392a38793a98397839873a27390735371a34140313270a9409840974087a38493807375a1a4718471a37143717031) = box27686_9_gram347_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x52b6b573b792b56292a0a940b7a8b2a852b6b265b2a3b5738273ba32b7a8b398b375b2658793ba83b7839873b57352739740b398b79475a38793b7839783987390735371a05150319740b39887a375a392a38793a98397839873a27390735371a34140313270a9409840974087a38493807375a1a4718471a37143717031 box27686_9_gram347_run0_eq (box27686_9_gram347_run32_eq)

def box27686_9_gram347 : Tree 12 := .close 63 0x52b6b573b792b56292a0a940b7a8b2a852b6b265b2a3b5738273ba32b7a8b398b375b2658793ba83b7839873b57352739740b398b79475a38793b7839783987390735371a05150319740b39887a375a392a38793a98397839873a27390735371a34140313270a9409840974087a38493807375a1a4718471a37143717031
private theorem box27686_9_gram347_checked : box27686_9_gram347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram346_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram347_run (by decide +kernel)

private def box27686_9_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram346_right.bind (run row27686Orientation.signs 32 0x7693967397537692637297629562769196719740914096b861a5769296715371a651a621862186b996b861a575a392a390a396715371a651a621862192a0a940914061a58273217376a282a1a0515031a62132a061a59873a2732173a653635232a097406320a67575a390a39783a273527360525371a051503132a0a94087a375a390a3a2735273a0735371a34140313270a940984075a38493a9838073914387a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_9_gram348_run0 : Option (Grid 12) := box27686_9_gram348_run0Rows.map Grid.ofRows
private theorem box27686_9_gram348_run0_eq : (box27686_9_gram346_right.bind (run row27686Orientation.signs 32 0x7693967397537692637297629562769196719740914096b861a5769296715371a651a621862186b996b861a575a392a390a396715371a651a621862192a0a940914061a58273217376a282a1a0515031a62132a061a59873a2732173a653635232a097406320a67575a390a39783a273527360525371a051503132a0a94087a375a390a3a2735273a0735371a34140313270a940984075a38493a9838073914387a1a4718471a3716371537143717031)) = box27686_9_gram348_run0 := by decide +kernel

private def box27686_9_gram348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram348_run0.bind (run row27686Orientation.signs 32 0x7693967397537692637297629562769196719740914096b861a5769296715371a651a621862186b996b861a575a392a390a396715371a651a621862192a0a940914061a58273217376a282a1a0515031a62132a061a59873a2732173a653635232a097406320a67575a390a39783a273))).map Grid.toRows)
private def box27686_9_gram348_run32 : Option (Grid 12) := box27686_9_gram348_run32Rows.map Grid.ofRows
private theorem box27686_9_gram348_run32_eq : (box27686_9_gram348_run0.bind (run row27686Orientation.signs 32 0x7693967397537692637297629562769196719740914096b861a5769296715371a651a621862186b996b861a575a392a390a396715371a651a621862192a0a940914061a58273217376a282a1a0515031a62132a061a59873a2732173a653635232a097406320a67575a390a39783a273)) = box27686_9_gram348_run32 := by decide +kernel

private def box27686_9_gram348_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram348_run32.bind (run row27686Orientation.signs 24 0x7693967397537692637297629562769196719740914096b861a5769296715371a651a621862186b996b861a575a392a3))).map Grid.toRows)
private def box27686_9_gram348_run64 : Option (Grid 12) := box27686_9_gram348_run64Rows.map Grid.ofRows
private theorem box27686_9_gram348_run64_eq : (box27686_9_gram348_run32.bind (run row27686Orientation.signs 24 0x7693967397537692637297629562769196719740914096b861a5769296715371a651a621862186b996b861a575a392a3)) = box27686_9_gram348_run64 := by decide +kernel

private theorem box27686_9_gram348_run : box27686_9_gram346_right.bind (run row27686Orientation.signs 88 0x7693967397537692637297629562769196719740914096b861a5769296715371a651a621862186b996b861a575a392a390a396715371a651a621862192a0a940914061a58273217376a282a1a0515031a62132a061a59873a2732173a653635232a097406320a67575a390a39783a273527360525371a051503132a0a94087a375a390a3a2735273a0735371a34140313270a940984075a38493a9838073914387a1a4718471a3716371537143717031) = box27686_9_gram348_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x7693967397537692637297629562769196719740914096b861a5769296715371a651a621862186b996b861a575a392a390a396715371a651a621862192a0a940914061a58273217376a282a1a0515031a62132a061a59873a2732173a653635232a097406320a67575a390a39783a273527360525371a051503132a0a94087a375a390a3a2735273a0735371a34140313270a940984075a38493a9838073914387a1a4718471a3716371537143717031 box27686_9_gram348_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x7693967397537692637297629562769196719740914096b861a5769296715371a651a621862186b996b861a575a392a390a396715371a651a621862192a0a940914061a58273217376a282a1a0515031a62132a061a59873a2732173a653635232a097406320a67575a390a39783a273 box27686_9_gram348_run32_eq (box27686_9_gram348_run64_eq))

def box27686_9_gram348 : Tree 12 := .close 88 0x7693967397537692637297629562769196719740914096b861a5769296715371a651a621862186b996b861a575a392a390a396715371a651a621862192a0a940914061a58273217376a282a1a0515031a62132a061a59873a2732173a653635232a097406320a67575a390a39783a273527360525371a051503132a0a94087a375a390a3a2735273a0735371a34140313270a940984075a38493a9838073914387a1a4718471a3716371537143717031
private theorem box27686_9_gram348_checked : box27686_9_gram348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram346_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram348_run (by decide +kernel)

def box27686_9_gram346 : Tree 12 := .split 1 0x97a3 1 7 (-100340092529788) box27686_9_gram347 box27686_9_gram348
private theorem box27686_9_gram346_checked : box27686_9_gram346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram342_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram346_run box27686_9_gram346_left_eq box27686_9_gram346_right_eq box27686_9_gram347_checked box27686_9_gram348_checked

def box27686_9_gram342 : Tree 12 := .split 9 0x98a3a940a03184a787a387a1a471a051a341 3 7 (1031904567684) box27686_9_gram343 box27686_9_gram346
private theorem box27686_9_gram342_checked : box27686_9_gram342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram341_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram342_run box27686_9_gram342_left_eq box27686_9_gram342_right_eq box27686_9_gram343_checked box27686_9_gram346_checked

private def box27686_9_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram341_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_9_gram349_run0 : Option (Grid 12) := box27686_9_gram349_run0Rows.map Grid.ofRows
private theorem box27686_9_gram349_run0_eq : (box27686_9_gram341_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_9_gram349_run0 := by decide +kernel

private theorem box27686_9_gram349_run : box27686_9_gram341_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_9_gram349_run0 :=
  box27686_9_gram349_run0_eq

def box27686_9_gram349 : Tree 12 := .close 1 0xa531
private theorem box27686_9_gram349_checked : box27686_9_gram349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram341_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram349_run (by decide +kernel)

def box27686_9_gram341 : Tree 12 := .split 6 0xa47150419230a17354714371 1 10 (177530639131422) box27686_9_gram342 box27686_9_gram349
private theorem box27686_9_gram341_checked : box27686_9_gram341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram340_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram341_run box27686_9_gram341_left_eq box27686_9_gram341_right_eq box27686_9_gram342_checked box27686_9_gram349_checked

private def box27686_9_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram340_right.bind (run row27686Orientation.signs 30 0xa0316320321050a3a27321736052a34132a021303210a27352732173a47132a0213075a350a3a273a031503132709230a173a073a371537143717031))).map Grid.toRows)
private def box27686_9_gram350_run0 : Option (Grid 12) := box27686_9_gram350_run0Rows.map Grid.ofRows
private theorem box27686_9_gram350_run0_eq : (box27686_9_gram340_right.bind (run row27686Orientation.signs 30 0xa0316320321050a3a27321736052a34132a021303210a27352732173a47132a0213075a350a3a273a031503132709230a173a073a371537143717031)) = box27686_9_gram350_run0 := by decide +kernel

private theorem box27686_9_gram350_run : box27686_9_gram340_right.bind (run row27686Orientation.signs 30 0xa0316320321050a3a27321736052a34132a021303210a27352732173a47132a0213075a350a3a273a031503132709230a173a073a371537143717031) = box27686_9_gram350_run0 :=
  box27686_9_gram350_run0_eq

private def box27686_9_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram350_run0 0 0 1 10 (171822793880888) false).map Grid.toRows)
private def box27686_9_gram350_left : Option (Grid 12) := box27686_9_gram350_leftRows.map Grid.ofRows
private theorem box27686_9_gram350_left_eq : splitChild? row27686Orientation.signs box27686_9_gram350_run0 0 0 1 10 (171822793880888) false = box27686_9_gram350_left := by decide +kernel

private def box27686_9_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram350_run0 0 0 1 10 (171822793880888) true).map Grid.toRows)
private def box27686_9_gram350_right : Option (Grid 12) := box27686_9_gram350_rightRows.map Grid.ofRows
private theorem box27686_9_gram350_right_eq : splitChild? row27686Orientation.signs box27686_9_gram350_run0 0 0 1 10 (171822793880888) true = box27686_9_gram350_right := by decide +kernel

private def box27686_9_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram350_left.bind (run row27686Orientation.signs 31 0x61a532a0a9409840a05150a3a2732173a6536352a03132a0a2735273a051a341a03132a084a7a67587a375a380a350a3a27387a1a471a051a341a03132a0))).map Grid.toRows)
private def box27686_9_gram351_run0 : Option (Grid 12) := box27686_9_gram351_run0Rows.map Grid.ofRows
private theorem box27686_9_gram351_run0_eq : (box27686_9_gram350_left.bind (run row27686Orientation.signs 31 0x61a532a0a9409840a05150a3a2732173a6536352a03132a0a2735273a051a341a03132a084a7a67587a375a380a350a3a27387a1a471a051a341a03132a0)) = box27686_9_gram351_run0 := by decide +kernel

private theorem box27686_9_gram351_run : box27686_9_gram350_left.bind (run row27686Orientation.signs 31 0x61a532a0a9409840a05150a3a2732173a6536352a03132a0a2735273a051a341a03132a084a7a67587a375a380a350a3a27387a1a471a051a341a03132a0) = box27686_9_gram351_run0 :=
  box27686_9_gram351_run0_eq

private def box27686_9_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram351_run0 0 0 3 7 (1031904567684) false).map Grid.toRows)
private def box27686_9_gram351_left : Option (Grid 12) := box27686_9_gram351_leftRows.map Grid.ofRows
private theorem box27686_9_gram351_left_eq : splitChild? row27686Orientation.signs box27686_9_gram351_run0 0 0 3 7 (1031904567684) false = box27686_9_gram351_left := by decide +kernel

private def box27686_9_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram351_run0 0 0 3 7 (1031904567684) true).map Grid.toRows)
private def box27686_9_gram351_right : Option (Grid 12) := box27686_9_gram351_rightRows.map Grid.ofRows
private theorem box27686_9_gram351_right_eq : splitChild? row27686Orientation.signs box27686_9_gram351_run0 0 0 3 7 (1031904567684) true = box27686_9_gram351_right := by decide +kernel

private def box27686_9_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram351_left.bind (run row27686Orientation.signs 32 0x97545493975395629652547196a092a0a940954096b875a392a390a3a2735273956260525471a341a03150314031862192a032a0a9409840213061a5a67575a392a390a380a350a38493a2738273527381732173a07382a1a471847153714371a34170314031a62132a0a94098402130321061a5a67587a375a371a390a38493a2732173a0738073537143717031a6212130))).map Grid.toRows)
private def box27686_9_gram352_run0 : Option (Grid 12) := box27686_9_gram352_run0Rows.map Grid.ofRows
private theorem box27686_9_gram352_run0_eq : (box27686_9_gram351_left.bind (run row27686Orientation.signs 32 0x97545493975395629652547196a092a0a940954096b875a392a390a3a2735273956260525471a341a03150314031862192a032a0a9409840213061a5a67575a392a390a380a350a38493a2738273527381732173a07382a1a471847153714371a34170314031a62132a0a94098402130321061a5a67587a375a371a390a38493a2732173a0738073537143717031a6212130)) = box27686_9_gram352_run0 := by decide +kernel

private def box27686_9_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram352_run0.bind (run row27686Orientation.signs 32 0x97545493975395629652547196a092a0a940954096b875a392a390a3a2735273956260525471a341a03150314031862192a032a0a9409840213061a5a67575a392a390a380a350a38493a273827352738173))).map Grid.toRows)
private def box27686_9_gram352_run32 : Option (Grid 12) := box27686_9_gram352_run32Rows.map Grid.ofRows
private theorem box27686_9_gram352_run32_eq : (box27686_9_gram352_run0.bind (run row27686Orientation.signs 32 0x97545493975395629652547196a092a0a940954096b875a392a390a3a2735273956260525471a341a03150314031862192a032a0a9409840213061a5a67575a392a390a380a350a38493a273827352738173)) = box27686_9_gram352_run32 := by decide +kernel

private def box27686_9_gram352_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram352_run32.bind (run row27686Orientation.signs 9 0x97545493975395629652547196a092a0a940))).map Grid.toRows)
private def box27686_9_gram352_run64 : Option (Grid 12) := box27686_9_gram352_run64Rows.map Grid.ofRows
private theorem box27686_9_gram352_run64_eq : (box27686_9_gram352_run32.bind (run row27686Orientation.signs 9 0x97545493975395629652547196a092a0a940)) = box27686_9_gram352_run64 := by decide +kernel

private theorem box27686_9_gram352_run : box27686_9_gram351_left.bind (run row27686Orientation.signs 73 0x97545493975395629652547196a092a0a940954096b875a392a390a3a2735273956260525471a341a03150314031862192a032a0a9409840213061a5a67575a392a390a380a350a38493a2738273527381732173a07382a1a471847153714371a34170314031a62132a0a94098402130321061a5a67587a375a371a390a38493a2732173a0738073537143717031a6212130) = box27686_9_gram352_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x97545493975395629652547196a092a0a940954096b875a392a390a3a2735273956260525471a341a03150314031862192a032a0a9409840213061a5a67575a392a390a380a350a38493a2738273527381732173a07382a1a471847153714371a34170314031a62132a0a94098402130321061a5a67587a375a371a390a38493a2732173a0738073537143717031a6212130 box27686_9_gram352_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x97545493975395629652547196a092a0a940954096b875a392a390a3a2735273956260525471a341a03150314031862192a032a0a9409840213061a5a67575a392a390a380a350a38493a273827352738173 box27686_9_gram352_run32_eq (box27686_9_gram352_run64_eq))

def box27686_9_gram352 : Tree 12 := .close 73 0x97545493975395629652547196a092a0a940954096b875a392a390a3a2735273956260525471a341a03150314031862192a032a0a9409840213061a5a67575a392a390a380a350a38493a2738273527381732173a07382a1a471847153714371a34170314031a62132a0a94098402130321061a5a67587a375a371a390a38493a2732173a0738073537143717031a6212130
private theorem box27686_9_gram352_checked : box27686_9_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram351_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram352_run (by decide +kernel)

private def box27686_9_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram351_right.bind (run row27686Orientation.signs 32 0x975497a354939753956296b898b692a3862196a092a032a0a9409840213086b996b861a590a380a38493a2738273527381732173605287a182a184715471a651a0314031a621862196a032a0a9409840213043a761a587a375a390a380a38493a2738273527381732173a0738073605287a182a18471a651a341a0314031a62132a0a9409840213043a761a5a67587a375a390a380a38493a2735273817321738471a3414031a62132a0a940984043a761a5a67587a375a390a3a2732173a0737031a6212130))).map Grid.toRows)
private def box27686_9_gram353_run0 : Option (Grid 12) := box27686_9_gram353_run0Rows.map Grid.ofRows
private theorem box27686_9_gram353_run0_eq : (box27686_9_gram351_right.bind (run row27686Orientation.signs 32 0x975497a354939753956296b898b692a3862196a092a032a0a9409840213086b996b861a590a380a38493a2738273527381732173605287a182a184715471a651a0314031a621862196a032a0a9409840213043a761a587a375a390a380a38493a2738273527381732173a0738073605287a182a18471a651a341a0314031a62132a0a9409840213043a761a5a67587a375a390a380a38493a2735273817321738471a3414031a62132a0a940984043a761a5a67587a375a390a3a2732173a0737031a6212130)) = box27686_9_gram353_run0 := by decide +kernel

private def box27686_9_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram353_run0.bind (run row27686Orientation.signs 32 0x975497a354939753956296b898b692a3862196a092a032a0a9409840213086b996b861a590a380a38493a2738273527381732173605287a182a184715471a651a0314031a621862196a032a0a9409840213043a761a587a375a390a380a38493a2738273527381732173a0738073605287a182a18471a651a341a0314031a62132a0a9409840))).map Grid.toRows)
private def box27686_9_gram353_run32 : Option (Grid 12) := box27686_9_gram353_run32Rows.map Grid.ofRows
private theorem box27686_9_gram353_run32_eq : (box27686_9_gram353_run0.bind (run row27686Orientation.signs 32 0x975497a354939753956296b898b692a3862196a092a032a0a9409840213086b996b861a590a380a38493a2738273527381732173605287a182a184715471a651a0314031a621862196a032a0a9409840213043a761a587a375a390a380a38493a2738273527381732173a0738073605287a182a18471a651a341a0314031a62132a0a9409840)) = box27686_9_gram353_run32 := by decide +kernel

private def box27686_9_gram353_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram353_run32.bind (run row27686Orientation.signs 32 0x975497a354939753956296b898b692a3862196a092a032a0a9409840213086b996b861a590a380a38493a2738273527381732173605287a182a184715471a651a0314031a621))).map Grid.toRows)
private def box27686_9_gram353_run64 : Option (Grid 12) := box27686_9_gram353_run64Rows.map Grid.ofRows
private theorem box27686_9_gram353_run64_eq : (box27686_9_gram353_run32.bind (run row27686Orientation.signs 32 0x975497a354939753956296b898b692a3862196a092a032a0a9409840213086b996b861a590a380a38493a2738273527381732173605287a182a184715471a651a0314031a621)) = box27686_9_gram353_run64 := by decide +kernel

private def box27686_9_gram353_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram353_run64.bind (run row27686Orientation.signs 3 0x975497a35493))).map Grid.toRows)
private def box27686_9_gram353_run96 : Option (Grid 12) := box27686_9_gram353_run96Rows.map Grid.ofRows
private theorem box27686_9_gram353_run96_eq : (box27686_9_gram353_run64.bind (run row27686Orientation.signs 3 0x975497a35493)) = box27686_9_gram353_run96 := by decide +kernel

private theorem box27686_9_gram353_run : box27686_9_gram351_right.bind (run row27686Orientation.signs 99 0x975497a354939753956296b898b692a3862196a092a032a0a9409840213086b996b861a590a380a38493a2738273527381732173605287a182a184715471a651a0314031a621862196a032a0a9409840213043a761a587a375a390a380a38493a2738273527381732173a0738073605287a182a18471a651a341a0314031a62132a0a9409840213043a761a5a67587a375a390a380a38493a2735273817321738471a3414031a62132a0a940984043a761a5a67587a375a390a3a2732173a0737031a6212130) = box27686_9_gram353_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0x975497a354939753956296b898b692a3862196a092a032a0a9409840213086b996b861a590a380a38493a2738273527381732173605287a182a184715471a651a0314031a621862196a032a0a9409840213043a761a587a375a390a380a38493a2738273527381732173a0738073605287a182a18471a651a341a0314031a62132a0a9409840213043a761a5a67587a375a390a380a38493a2735273817321738471a3414031a62132a0a940984043a761a5a67587a375a390a3a2732173a0737031a6212130 box27686_9_gram353_run0_eq (run_from_eq row27686Orientation.signs 32 35 0x975497a354939753956296b898b692a3862196a092a032a0a9409840213086b996b861a590a380a38493a2738273527381732173605287a182a184715471a651a0314031a621862196a032a0a9409840213043a761a587a375a390a380a38493a2738273527381732173a0738073605287a182a18471a651a341a0314031a62132a0a9409840 box27686_9_gram353_run32_eq (run_from_eq row27686Orientation.signs 32 3 0x975497a354939753956296b898b692a3862196a092a032a0a9409840213086b996b861a590a380a38493a2738273527381732173605287a182a184715471a651a0314031a621 box27686_9_gram353_run64_eq (box27686_9_gram353_run96_eq)))

def box27686_9_gram353 : Tree 12 := .close 99 0x975497a354939753956296b898b692a3862196a092a032a0a9409840213086b996b861a590a380a38493a2738273527381732173605287a182a184715471a651a0314031a621862196a032a0a9409840213043a761a587a375a390a380a38493a2738273527381732173a0738073605287a182a18471a651a341a0314031a62132a0a9409840213043a761a5a67587a375a390a380a38493a2735273817321738471a3414031a62132a0a940984043a761a5a67587a375a390a3a2732173a0737031a6212130
private theorem box27686_9_gram353_checked : box27686_9_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram351_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram353_run (by decide +kernel)

def box27686_9_gram351 : Tree 12 := .split 31 0x61a532a0a9409840a05150a3a2732173a6536352a03132a0a2735273a051a341a03132a084a7a67587a375a380a350a3a27387a1a471a051a341a03132a0 3 7 (1031904567684) box27686_9_gram352 box27686_9_gram353
private theorem box27686_9_gram351_checked : box27686_9_gram351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram350_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram351_run box27686_9_gram351_left_eq box27686_9_gram351_right_eq box27686_9_gram352_checked box27686_9_gram353_checked

private def box27686_9_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram350_right.bind (run row27686Orientation.signs 1 0x73a1))).map Grid.toRows)
private def box27686_9_gram354_run0 : Option (Grid 12) := box27686_9_gram354_run0Rows.map Grid.ofRows
private theorem box27686_9_gram354_run0_eq : (box27686_9_gram350_right.bind (run row27686Orientation.signs 1 0x73a1)) = box27686_9_gram354_run0 := by decide +kernel

private theorem box27686_9_gram354_run : box27686_9_gram350_right.bind (run row27686Orientation.signs 1 0x73a1) = box27686_9_gram354_run0 :=
  box27686_9_gram354_run0_eq

def box27686_9_gram354 : Tree 12 := .close 1 0x73a1
private theorem box27686_9_gram354_checked : box27686_9_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram350_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram354_run (by decide +kernel)

def box27686_9_gram350 : Tree 12 := .split 30 0xa0316320321050a3a27321736052a34132a021303210a27352732173a47132a0213075a350a3a273a031503132709230a173a073a371537143717031 1 10 (171822793880888) box27686_9_gram351 box27686_9_gram354
private theorem box27686_9_gram350_checked : box27686_9_gram350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram340_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram350_run box27686_9_gram350_left_eq box27686_9_gram350_right_eq box27686_9_gram351_checked box27686_9_gram354_checked

def box27686_9_gram340 : Tree 12 := .split 4 0x9541547175a3a931 1 7 (-88640651402745) box27686_9_gram341 box27686_9_gram350
private theorem box27686_9_gram340_checked : box27686_9_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram330_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram340_run box27686_9_gram340_left_eq box27686_9_gram340_right_eq box27686_9_gram341_checked box27686_9_gram350_checked

def box27686_9_gram330 : Tree 12 := .split 3 0x43a7a471a351 3 7 (-11003575320874) box27686_9_gram331 box27686_9_gram340
theorem box27686_9_gram330_checked : box27686_9_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram250_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram330_run box27686_9_gram330_left_eq box27686_9_gram330_right_eq box27686_9_gram331_checked box27686_9_gram340_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
