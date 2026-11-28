module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_16_gram337_run : box27686_16_gram325_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram325_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram325_right

private def box27686_16_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram325_right 0 0 3 7 (-19883711533846) false).map Grid.toRows)
private def box27686_16_gram337_left : Option (Grid 12) := box27686_16_gram337_leftRows.map Grid.ofRows
private theorem box27686_16_gram337_left_eq : splitChild? row27686Orientation.signs box27686_16_gram325_right 0 0 3 7 (-19883711533846) false = box27686_16_gram337_left := by decide +kernel

private def box27686_16_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram325_right 0 0 3 7 (-19883711533846) true).map Grid.toRows)
private def box27686_16_gram337_right : Option (Grid 12) := box27686_16_gram337_rightRows.map Grid.ofRows
private theorem box27686_16_gram337_right_eq : splitChild? row27686Orientation.signs box27686_16_gram325_right 0 0 3 7 (-19883711533846) true = box27686_16_gram337_right := by decide +kernel

private def box27686_16_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram337_left.bind (run row27686Orientation.signs 15 0x84715031849380919871537140313270974087a375a39143a37143717031))).map Grid.toRows)
private def box27686_16_gram338_run0 : Option (Grid 12) := box27686_16_gram338_run0Rows.map Grid.ofRows
private theorem box27686_16_gram338_run0_eq : (box27686_16_gram337_left.bind (run row27686Orientation.signs 15 0x84715031849380919871537140313270974087a375a39143a37143717031)) = box27686_16_gram338_run0 := by decide +kernel

private theorem box27686_16_gram338_run : box27686_16_gram337_left.bind (run row27686Orientation.signs 15 0x84715031849380919871537140313270974087a375a39143a37143717031) = box27686_16_gram338_run0 :=
  box27686_16_gram338_run0_eq

private def box27686_16_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram338_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram338_left : Option (Grid 12) := box27686_16_gram338_leftRows.map Grid.ofRows
private theorem box27686_16_gram338_left_eq : splitChild? row27686Orientation.signs box27686_16_gram338_run0 0 0 1 10 (149210258988269) false = box27686_16_gram338_left := by decide +kernel

private def box27686_16_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram338_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram338_right : Option (Grid 12) := box27686_16_gram338_rightRows.map Grid.ofRows
private theorem box27686_16_gram338_right_eq : splitChild? row27686Orientation.signs box27686_16_gram338_run0 0 0 1 10 (149210258988269) true = box27686_16_gram338_right := by decide +kernel

private def box27686_16_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram338_left.bind (run row27686Orientation.signs 12 0xb3989873973197408793984080a3a051a041504154a1a471))).map Grid.toRows)
private def box27686_16_gram339_run0 : Option (Grid 12) := box27686_16_gram339_run0Rows.map Grid.ofRows
private theorem box27686_16_gram339_run0_eq : (box27686_16_gram338_left.bind (run row27686Orientation.signs 12 0xb3989873973197408793984080a3a051a041504154a1a471)) = box27686_16_gram339_run0 := by decide +kernel

private theorem box27686_16_gram339_run : box27686_16_gram338_left.bind (run row27686Orientation.signs 12 0xb3989873973197408793984080a3a051a041504154a1a471) = box27686_16_gram339_run0 :=
  box27686_16_gram339_run0_eq

private def box27686_16_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram339_run0 0 0 1 7 (-103035995500933) false).map Grid.toRows)
private def box27686_16_gram339_left : Option (Grid 12) := box27686_16_gram339_leftRows.map Grid.ofRows
private theorem box27686_16_gram339_left_eq : splitChild? row27686Orientation.signs box27686_16_gram339_run0 0 0 1 7 (-103035995500933) false = box27686_16_gram339_left := by decide +kernel

private def box27686_16_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram339_run0 0 0 1 7 (-103035995500933) true).map Grid.toRows)
private def box27686_16_gram339_right : Option (Grid 12) := box27686_16_gram339_rightRows.map Grid.ofRows
private theorem box27686_16_gram339_right_eq : splitChild? row27686Orientation.signs box27686_16_gram339_run0 0 0 1 7 (-103035995500933) true = box27686_16_gram339_right := by decide +kernel

private def box27686_16_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram339_left.bind (run row27686Orientation.signs 32 0xb273b753b253b562b352b732b3a952b6b265b2a3ba83b783b573a940b3a9b398b79497a3a983b7839873a27352738741a341a0413270a940974087a38493904375a1a471a371537143717031))).map Grid.toRows)
private def box27686_16_gram340_run0 : Option (Grid 12) := box27686_16_gram340_run0Rows.map Grid.ofRows
private theorem box27686_16_gram340_run0_eq : (box27686_16_gram339_left.bind (run row27686Orientation.signs 32 0xb273b753b253b562b352b732b3a952b6b265b2a3ba83b783b573a940b3a9b398b79497a3a983b7839873a27352738741a341a0413270a940974087a38493904375a1a471a371537143717031)) = box27686_16_gram340_run0 := by decide +kernel

private def box27686_16_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram340_run0.bind (run row27686Orientation.signs 6 0xb273b753b253b562b352b732))).map Grid.toRows)
private def box27686_16_gram340_run32 : Option (Grid 12) := box27686_16_gram340_run32Rows.map Grid.ofRows
private theorem box27686_16_gram340_run32_eq : (box27686_16_gram340_run0.bind (run row27686Orientation.signs 6 0xb273b753b253b562b352b732)) = box27686_16_gram340_run32 := by decide +kernel

private theorem box27686_16_gram340_run : box27686_16_gram339_left.bind (run row27686Orientation.signs 38 0xb273b753b253b562b352b732b3a952b6b265b2a3ba83b783b573a940b3a9b398b79497a3a983b7839873a27352738741a341a0413270a940974087a38493904375a1a471a371537143717031) = box27686_16_gram340_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb273b753b253b562b352b732b3a952b6b265b2a3ba83b783b573a940b3a9b398b79497a3a983b7839873a27352738741a341a0413270a940974087a38493904375a1a471a371537143717031 box27686_16_gram340_run0_eq (box27686_16_gram340_run32_eq)

def box27686_16_gram340 : Tree 12 := .close 38 0xb273b753b253b562b352b732b3a952b6b265b2a3ba83b783b573a940b3a9b398b79497a3a983b7839873a27352738741a341a0413270a940974087a38493904375a1a471a371537143717031
private theorem box27686_16_gram340_checked : box27686_16_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram339_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram340_run (by decide +kernel)

private def box27686_16_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram339_right.bind (run row27686Orientation.signs 32 0x52969673927397537653763263b995b6b375b573b7929610b39861a5b265b7949873b573957392739173a653765363526052973192a0a940974091406320b398b794b7839873527390436052a0518741a04150419731503140313270974087a38493a273527375a154a1a471a371537143717031))).map Grid.toRows)
private def box27686_16_gram341_run0 : Option (Grid 12) := box27686_16_gram341_run0Rows.map Grid.ofRows
private theorem box27686_16_gram341_run0_eq : (box27686_16_gram339_right.bind (run row27686Orientation.signs 32 0x52969673927397537653763263b995b6b375b573b7929610b39861a5b265b7949873b573957392739173a653765363526052973192a0a940974091406320b398b794b7839873527390436052a0518741a04150419731503140313270974087a38493a273527375a154a1a471a371537143717031)) = box27686_16_gram341_run0 := by decide +kernel

private def box27686_16_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram341_run0.bind (run row27686Orientation.signs 26 0x52969673927397537653763263b995b6b375b573b7929610b39861a5b265b7949873b573957392739173a6537653635260529731))).map Grid.toRows)
private def box27686_16_gram341_run32 : Option (Grid 12) := box27686_16_gram341_run32Rows.map Grid.ofRows
private theorem box27686_16_gram341_run32_eq : (box27686_16_gram341_run0.bind (run row27686Orientation.signs 26 0x52969673927397537653763263b995b6b375b573b7929610b39861a5b265b7949873b573957392739173a6537653635260529731)) = box27686_16_gram341_run32 := by decide +kernel

private theorem box27686_16_gram341_run : box27686_16_gram339_right.bind (run row27686Orientation.signs 58 0x52969673927397537653763263b995b6b375b573b7929610b39861a5b265b7949873b573957392739173a653765363526052973192a0a940974091406320b398b794b7839873527390436052a0518741a04150419731503140313270974087a38493a273527375a154a1a471a371537143717031) = box27686_16_gram341_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x52969673927397537653763263b995b6b375b573b7929610b39861a5b265b7949873b573957392739173a653765363526052973192a0a940974091406320b398b794b7839873527390436052a0518741a04150419731503140313270974087a38493a273527375a154a1a471a371537143717031 box27686_16_gram341_run0_eq (box27686_16_gram341_run32_eq)

def box27686_16_gram341 : Tree 12 := .close 58 0x52969673927397537653763263b995b6b375b573b7929610b39861a5b265b7949873b573957392739173a653765363526052973192a0a940974091406320b398b794b7839873527390436052a0518741a04150419731503140313270974087a38493a273527375a154a1a471a371537143717031
private theorem box27686_16_gram341_checked : box27686_16_gram341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram339_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram341_run (by decide +kernel)

def box27686_16_gram339 : Tree 12 := .split 12 0xb3989873973197408793984080a3a051a041504154a1a471 1 7 (-103035995500933) box27686_16_gram340 box27686_16_gram341
private theorem box27686_16_gram339_checked : box27686_16_gram339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram338_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram339_run box27686_16_gram339_left_eq box27686_16_gram339_right_eq box27686_16_gram340_checked box27686_16_gram341_checked

private def box27686_16_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram338_right.bind (run row27686Orientation.signs 9 0xb783b39887939873984087a380a3a371a041))).map Grid.toRows)
private def box27686_16_gram342_run0 : Option (Grid 12) := box27686_16_gram342_run0Rows.map Grid.ofRows
private theorem box27686_16_gram342_run0_eq : (box27686_16_gram338_right.bind (run row27686Orientation.signs 9 0xb783b39887939873984087a380a3a371a041)) = box27686_16_gram342_run0 := by decide +kernel

private theorem box27686_16_gram342_run : box27686_16_gram338_right.bind (run row27686Orientation.signs 9 0xb783b39887939873984087a380a3a371a041) = box27686_16_gram342_run0 :=
  box27686_16_gram342_run0_eq

private def box27686_16_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram342_run0 0 0 1 7 (-103035995500933) false).map Grid.toRows)
private def box27686_16_gram342_left : Option (Grid 12) := box27686_16_gram342_leftRows.map Grid.ofRows
private theorem box27686_16_gram342_left_eq : splitChild? row27686Orientation.signs box27686_16_gram342_run0 0 0 1 7 (-103035995500933) false = box27686_16_gram342_left := by decide +kernel

private def box27686_16_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram342_run0 0 0 1 7 (-103035995500933) true).map Grid.toRows)
private def box27686_16_gram342_right : Option (Grid 12) := box27686_16_gram342_rightRows.map Grid.ofRows
private theorem box27686_16_gram342_right_eq : splitChild? row27686Orientation.signs box27686_16_gram342_run0 0 0 1 7 (-103035995500933) true = box27686_16_gram342_right := by decide +kernel

private def box27686_16_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram342_left.bind (run row27686Orientation.signs 22 0x52b6b265b2a3b573ba81b781b7a8b1988793b193ba83b3989873a27352733270974087a375a1a37153717031))).map Grid.toRows)
private def box27686_16_gram343_run0 : Option (Grid 12) := box27686_16_gram343_run0Rows.map Grid.ofRows
private theorem box27686_16_gram343_run0_eq : (box27686_16_gram342_left.bind (run row27686Orientation.signs 22 0x52b6b265b2a3b573ba81b781b7a8b1988793b193ba83b3989873a27352733270974087a375a1a37153717031)) = box27686_16_gram343_run0 := by decide +kernel

private theorem box27686_16_gram343_run : box27686_16_gram342_left.bind (run row27686Orientation.signs 22 0x52b6b265b2a3b573ba81b781b7a8b1988793b193ba83b3989873a27352733270974087a375a1a37153717031) = box27686_16_gram343_run0 :=
  box27686_16_gram343_run0_eq

def box27686_16_gram343 : Tree 12 := .close 22 0x52b6b265b2a3b573ba81b781b7a8b1988793b193ba83b3989873a27352733270974087a375a1a37153717031
private theorem box27686_16_gram343_checked : box27686_16_gram343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram342_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram343_run (by decide +kernel)

private def box27686_16_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram342_right.bind (run row27686Orientation.signs 32 0x52969673527376926352763232a0961063b995b8b39861a592a39873b57395738573a27352739173a653b792635260528571973192a032a0a940974091406320b398b265b79492a390a387939873b573a27352736052a0419731503140313270a94097409140b79487a3a98390835273a073807375a1a471a3715371437197317031))).map Grid.toRows)
private def box27686_16_gram344_run0 : Option (Grid 12) := box27686_16_gram344_run0Rows.map Grid.ofRows
private theorem box27686_16_gram344_run0_eq : (box27686_16_gram342_right.bind (run row27686Orientation.signs 32 0x52969673527376926352763232a0961063b995b8b39861a592a39873b57395738573a27352739173a653b792635260528571973192a032a0a940974091406320b398b265b79492a390a387939873b573a27352736052a0419731503140313270a94097409140b79487a3a98390835273a073807375a1a471a3715371437197317031)) = box27686_16_gram344_run0 := by decide +kernel

private def box27686_16_gram344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram344_run0.bind (run row27686Orientation.signs 32 0x52969673527376926352763232a0961063b995b8b39861a592a39873b57395738573a27352739173a653b792635260528571973192a032a0a940974091406320b398))).map Grid.toRows)
private def box27686_16_gram344_run32 : Option (Grid 12) := box27686_16_gram344_run32Rows.map Grid.ofRows
private theorem box27686_16_gram344_run32_eq : (box27686_16_gram344_run0.bind (run row27686Orientation.signs 32 0x52969673527376926352763232a0961063b995b8b39861a592a39873b57395738573a27352739173a653b792635260528571973192a032a0a940974091406320b398)) = box27686_16_gram344_run32 := by decide +kernel

private def box27686_16_gram344_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram344_run32.bind (run row27686Orientation.signs 1 0x5296))).map Grid.toRows)
private def box27686_16_gram344_run64 : Option (Grid 12) := box27686_16_gram344_run64Rows.map Grid.ofRows
private theorem box27686_16_gram344_run64_eq : (box27686_16_gram344_run32.bind (run row27686Orientation.signs 1 0x5296)) = box27686_16_gram344_run64 := by decide +kernel

private theorem box27686_16_gram344_run : box27686_16_gram342_right.bind (run row27686Orientation.signs 65 0x52969673527376926352763232a0961063b995b8b39861a592a39873b57395738573a27352739173a653b792635260528571973192a032a0a940974091406320b398b265b79492a390a387939873b573a27352736052a0419731503140313270a94097409140b79487a3a98390835273a073807375a1a471a3715371437197317031) = box27686_16_gram344_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x52969673527376926352763232a0961063b995b8b39861a592a39873b57395738573a27352739173a653b792635260528571973192a032a0a940974091406320b398b265b79492a390a387939873b573a27352736052a0419731503140313270a94097409140b79487a3a98390835273a073807375a1a471a3715371437197317031 box27686_16_gram344_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x52969673527376926352763232a0961063b995b8b39861a592a39873b57395738573a27352739173a653b792635260528571973192a032a0a940974091406320b398 box27686_16_gram344_run32_eq (box27686_16_gram344_run64_eq))

def box27686_16_gram344 : Tree 12 := .close 65 0x52969673527376926352763232a0961063b995b8b39861a592a39873b57395738573a27352739173a653b792635260528571973192a032a0a940974091406320b398b265b79492a390a387939873b573a27352736052a0419731503140313270a94097409140b79487a3a98390835273a073807375a1a471a3715371437197317031
private theorem box27686_16_gram344_checked : box27686_16_gram344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram342_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram344_run (by decide +kernel)

def box27686_16_gram342 : Tree 12 := .split 9 0xb783b39887939873984087a380a3a371a041 1 7 (-103035995500933) box27686_16_gram343 box27686_16_gram344
private theorem box27686_16_gram342_checked : box27686_16_gram342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram338_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram342_run box27686_16_gram342_left_eq box27686_16_gram342_right_eq box27686_16_gram343_checked box27686_16_gram344_checked

def box27686_16_gram338 : Tree 12 := .split 15 0x84715031849380919871537140313270974087a375a39143a37143717031 1 10 (149210258988269) box27686_16_gram339 box27686_16_gram342
private theorem box27686_16_gram338_checked : box27686_16_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram337_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram338_run box27686_16_gram338_left_eq box27686_16_gram338_right_eq box27686_16_gram339_checked box27686_16_gram342_checked

private def box27686_16_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram337_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_16_gram345_run0 : Option (Grid 12) := box27686_16_gram345_run0Rows.map Grid.ofRows
private theorem box27686_16_gram345_run0_eq : (box27686_16_gram337_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_16_gram345_run0 := by decide +kernel

private theorem box27686_16_gram345_run : box27686_16_gram337_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_16_gram345_run0 :=
  box27686_16_gram345_run0_eq

private def box27686_16_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram345_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram345_left : Option (Grid 12) := box27686_16_gram345_leftRows.map Grid.ofRows
private theorem box27686_16_gram345_left_eq : splitChild? row27686Orientation.signs box27686_16_gram345_run0 0 0 1 10 (149210258988269) false = box27686_16_gram345_left := by decide +kernel

private def box27686_16_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram345_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram345_right : Option (Grid 12) := box27686_16_gram345_rightRows.map Grid.ofRows
private theorem box27686_16_gram345_right_eq : splitChild? row27686Orientation.signs box27686_16_gram345_run0 0 0 1 10 (149210258988269) true = box27686_16_gram345_right := by decide +kernel

private theorem box27686_16_gram346_run : box27686_16_gram345_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram345_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram345_left

private def box27686_16_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram345_left 0 0 1 7 (-103035995500933) false).map Grid.toRows)
private def box27686_16_gram346_left : Option (Grid 12) := box27686_16_gram346_leftRows.map Grid.ofRows
private theorem box27686_16_gram346_left_eq : splitChild? row27686Orientation.signs box27686_16_gram345_left 0 0 1 7 (-103035995500933) false = box27686_16_gram346_left := by decide +kernel

private def box27686_16_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram345_left 0 0 1 7 (-103035995500933) true).map Grid.toRows)
private def box27686_16_gram346_right : Option (Grid 12) := box27686_16_gram346_rightRows.map Grid.ofRows
private theorem box27686_16_gram346_right_eq : splitChild? row27686Orientation.signs box27686_16_gram345_left 0 0 1 7 (-103035995500933) true = box27686_16_gram346_right := by decide +kernel

private def box27686_16_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram346_left.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8a3b8b2a852b6b375b265b573ba32b73282b1a94052b6b1a5b375b26590a3b573b792b7a8b375b265b573b792ba81b198b265b193b5738273817392a0a9409140b3988793b7839873a05150319740b398b79497a387a392a390a38793a9839873a27352739173217398715371a341a041504140313270a940974087a3a073914375a154a1a471a37143717031))).map Grid.toRows)
private def box27686_16_gram347_run0 : Option (Grid 12) := box27686_16_gram347_run0Rows.map Grid.ofRows
private theorem box27686_16_gram347_run0_eq : (box27686_16_gram346_left.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8a3b8b2a852b6b375b265b573ba32b73282b1a94052b6b1a5b375b26590a3b573b792b7a8b375b265b573b792ba81b198b265b193b5738273817392a0a9409140b3988793b7839873a05150319740b398b79497a387a392a390a38793a9839873a27352739173217398715371a341a041504140313270a940974087a3a073914375a154a1a471a37143717031)) = box27686_16_gram347_run0 := by decide +kernel

private def box27686_16_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram347_run0.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8a3b8b2a852b6b375b265b573ba32b73282b1a94052b6b1a5b375b26590a3b573b792b7a8b375b265b573b792ba81b198b265b193b5738273817392a0a9409140b3988793b7839873a0515031))).map Grid.toRows)
private def box27686_16_gram347_run32 : Option (Grid 12) := box27686_16_gram347_run32Rows.map Grid.ofRows
private theorem box27686_16_gram347_run32_eq : (box27686_16_gram347_run0.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8a3b8b2a852b6b375b265b573ba32b73282b1a94052b6b1a5b375b26590a3b573b792b7a8b375b265b573b792ba81b198b265b193b5738273817392a0a9409140b3988793b7839873a0515031)) = box27686_16_gram347_run32 := by decide +kernel

private def box27686_16_gram347_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram347_run32.bind (run row27686Orientation.signs 10 0xb253b562b3a9a9b8a3b8b2a852b6b375b265b573))).map Grid.toRows)
private def box27686_16_gram347_run64 : Option (Grid 12) := box27686_16_gram347_run64Rows.map Grid.ofRows
private theorem box27686_16_gram347_run64_eq : (box27686_16_gram347_run32.bind (run row27686Orientation.signs 10 0xb253b562b3a9a9b8a3b8b2a852b6b375b265b573)) = box27686_16_gram347_run64 := by decide +kernel

private theorem box27686_16_gram347_run : box27686_16_gram346_left.bind (run row27686Orientation.signs 74 0xb253b562b3a9a9b8a3b8b2a852b6b375b265b573ba32b73282b1a94052b6b1a5b375b26590a3b573b792b7a8b375b265b573b792ba81b198b265b193b5738273817392a0a9409140b3988793b7839873a05150319740b398b79497a387a392a390a38793a9839873a27352739173217398715371a341a041504140313270a940974087a3a073914375a154a1a471a37143717031) = box27686_16_gram347_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0xb253b562b3a9a9b8a3b8b2a852b6b375b265b573ba32b73282b1a94052b6b1a5b375b26590a3b573b792b7a8b375b265b573b792ba81b198b265b193b5738273817392a0a9409140b3988793b7839873a05150319740b398b79497a387a392a390a38793a9839873a27352739173217398715371a341a041504140313270a940974087a3a073914375a154a1a471a37143717031 box27686_16_gram347_run0_eq (run_from_eq row27686Orientation.signs 32 10 0xb253b562b3a9a9b8a3b8b2a852b6b375b265b573ba32b73282b1a94052b6b1a5b375b26590a3b573b792b7a8b375b265b573b792ba81b198b265b193b5738273817392a0a9409140b3988793b7839873a0515031 box27686_16_gram347_run32_eq (box27686_16_gram347_run64_eq))

def box27686_16_gram347 : Tree 12 := .close 74 0xb253b562b3a9a9b8a3b8b2a852b6b375b265b573ba32b73282b1a94052b6b1a5b375b26590a3b573b792b7a8b375b265b573b792ba81b198b265b193b5738273817392a0a9409140b3988793b7839873a05150319740b398b79497a387a392a390a38793a9839873a27352739173217398715371a341a041504140313270a940974087a3a073914375a154a1a471a37143717031
private theorem box27686_16_gram347_checked : box27686_16_gram347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram346_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram347_run (by decide +kernel)

private def box27686_16_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram346_right.bind (run row27686Orientation.signs 31 0x50316320b398879398736052a9409840974080a384935273987184715371a051a0415041503140313270974084a787a375a154a1a471a371537143717031))).map Grid.toRows)
private def box27686_16_gram348_run0 : Option (Grid 12) := box27686_16_gram348_run0Rows.map Grid.ofRows
private theorem box27686_16_gram348_run0_eq : (box27686_16_gram346_right.bind (run row27686Orientation.signs 31 0x50316320b398879398736052a9409840974080a384935273987184715371a051a0415041503140313270974084a787a375a154a1a471a371537143717031)) = box27686_16_gram348_run0 := by decide +kernel

private theorem box27686_16_gram348_run : box27686_16_gram346_right.bind (run row27686Orientation.signs 31 0x50316320b398879398736052a9409840974080a384935273987184715371a051a0415041503140313270974084a787a375a154a1a471a371537143717031) = box27686_16_gram348_run0 :=
  box27686_16_gram348_run0_eq

private def box27686_16_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram348_run0 0 0 3 7 (-13914979958023) false).map Grid.toRows)
private def box27686_16_gram348_left : Option (Grid 12) := box27686_16_gram348_leftRows.map Grid.ofRows
private theorem box27686_16_gram348_left_eq : splitChild? row27686Orientation.signs box27686_16_gram348_run0 0 0 3 7 (-13914979958023) false = box27686_16_gram348_left := by decide +kernel

private def box27686_16_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram348_run0 0 0 3 7 (-13914979958023) true).map Grid.toRows)
private def box27686_16_gram348_right : Option (Grid 12) := box27686_16_gram348_rightRows.map Grid.ofRows
private theorem box27686_16_gram348_right_eq : splitChild? row27686Orientation.signs box27686_16_gram348_run0 0 0 3 7 (-13914979958023) true = box27686_16_gram348_right := by decide +kernel

private def box27686_16_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram348_left.bind (run row27686Orientation.signs 32 0x76939673765363727632769196819731914086b963b996b861a5b375b794b783a62186219610b39861a58793978390839873a27382739173817321738073a6536352605253713270974087a375a387935273a371537170313270))).map Grid.toRows)
private def box27686_16_gram349_run0 : Option (Grid 12) := box27686_16_gram349_run0Rows.map Grid.ofRows
private theorem box27686_16_gram349_run0_eq : (box27686_16_gram348_left.bind (run row27686Orientation.signs 32 0x76939673765363727632769196819731914086b963b996b861a5b375b794b783a62186219610b39861a58793978390839873a27382739173817321738073a6536352605253713270974087a375a387935273a371537170313270)) = box27686_16_gram349_run0 := by decide +kernel

private def box27686_16_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram349_run0.bind (run row27686Orientation.signs 13 0x76939673765363727632769196819731914086b963b996b861a5))).map Grid.toRows)
private def box27686_16_gram349_run32 : Option (Grid 12) := box27686_16_gram349_run32Rows.map Grid.ofRows
private theorem box27686_16_gram349_run32_eq : (box27686_16_gram349_run0.bind (run row27686Orientation.signs 13 0x76939673765363727632769196819731914086b963b996b861a5)) = box27686_16_gram349_run32 := by decide +kernel

private theorem box27686_16_gram349_run : box27686_16_gram348_left.bind (run row27686Orientation.signs 45 0x76939673765363727632769196819731914086b963b996b861a5b375b794b783a62186219610b39861a58793978390839873a27382739173817321738073a6536352605253713270974087a375a387935273a371537170313270) = box27686_16_gram349_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x76939673765363727632769196819731914086b963b996b861a5b375b794b783a62186219610b39861a58793978390839873a27382739173817321738073a6536352605253713270974087a375a387935273a371537170313270 box27686_16_gram349_run0_eq (box27686_16_gram349_run32_eq)

def box27686_16_gram349 : Tree 12 := .close 45 0x76939673765363727632769196819731914086b963b996b861a5b375b794b783a62186219610b39861a58793978390839873a27382739173817321738073a6536352605253713270974087a375a387935273a371537170313270
private theorem box27686_16_gram349_checked : box27686_16_gram349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram348_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram349_run (by decide +kernel)

private def box27686_16_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram348_right.bind (run row27686Orientation.signs 32 0x97637653967263729762763276919681862186b963b996b861a5b375b573b792a62186219610b39861a5b26592a39873b573a2738273527391738173217360525371a62192a03270a94097409140b39861a5b79497a387a375a390a38793a983b7839873a27352732173a6536352a371537170313270))).map Grid.toRows)
private def box27686_16_gram350_run0 : Option (Grid 12) := box27686_16_gram350_run0Rows.map Grid.ofRows
private theorem box27686_16_gram350_run0_eq : (box27686_16_gram348_right.bind (run row27686Orientation.signs 32 0x97637653967263729762763276919681862186b963b996b861a5b375b573b792a62186219610b39861a5b26592a39873b573a2738273527391738173217360525371a62192a03270a94097409140b39861a5b79497a387a375a390a38793a983b7839873a27352732173a6536352a371537170313270)) = box27686_16_gram350_run0 := by decide +kernel

private def box27686_16_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram350_run0.bind (run row27686Orientation.signs 27 0x97637653967263729762763276919681862186b963b996b861a5b375b573b792a62186219610b39861a5b26592a39873b573a2738273))).map Grid.toRows)
private def box27686_16_gram350_run32 : Option (Grid 12) := box27686_16_gram350_run32Rows.map Grid.ofRows
private theorem box27686_16_gram350_run32_eq : (box27686_16_gram350_run0.bind (run row27686Orientation.signs 27 0x97637653967263729762763276919681862186b963b996b861a5b375b573b792a62186219610b39861a5b26592a39873b573a2738273)) = box27686_16_gram350_run32 := by decide +kernel

private theorem box27686_16_gram350_run : box27686_16_gram348_right.bind (run row27686Orientation.signs 59 0x97637653967263729762763276919681862186b963b996b861a5b375b573b792a62186219610b39861a5b26592a39873b573a2738273527391738173217360525371a62192a03270a94097409140b39861a5b79497a387a375a390a38793a983b7839873a27352732173a6536352a371537170313270) = box27686_16_gram350_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x97637653967263729762763276919681862186b963b996b861a5b375b573b792a62186219610b39861a5b26592a39873b573a2738273527391738173217360525371a62192a03270a94097409140b39861a5b79497a387a375a390a38793a983b7839873a27352732173a6536352a371537170313270 box27686_16_gram350_run0_eq (box27686_16_gram350_run32_eq)

def box27686_16_gram350 : Tree 12 := .close 59 0x97637653967263729762763276919681862186b963b996b861a5b375b573b792a62186219610b39861a5b26592a39873b573a2738273527391738173217360525371a62192a03270a94097409140b39861a5b79497a387a375a390a38793a983b7839873a27352732173a6536352a371537170313270
private theorem box27686_16_gram350_checked : box27686_16_gram350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram348_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram350_run (by decide +kernel)

def box27686_16_gram348 : Tree 12 := .split 31 0x50316320b398879398736052a9409840974080a384935273987184715371a051a0415041503140313270974084a787a375a154a1a471a371537143717031 3 7 (-13914979958023) box27686_16_gram349 box27686_16_gram350
private theorem box27686_16_gram348_checked : box27686_16_gram348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram346_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram348_run box27686_16_gram348_left_eq box27686_16_gram348_right_eq box27686_16_gram349_checked box27686_16_gram350_checked

def box27686_16_gram346 : Tree 12 := .split 0 0x0 1 7 (-103035995500933) box27686_16_gram347 box27686_16_gram348
private theorem box27686_16_gram346_checked : box27686_16_gram346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram345_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram346_run box27686_16_gram346_left_eq box27686_16_gram346_right_eq box27686_16_gram347_checked box27686_16_gram348_checked

private def box27686_16_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram345_right.bind (run row27686Orientation.signs 12 0x9840849398408493847184a787a380a387a1a471a371a041))).map Grid.toRows)
private def box27686_16_gram351_run0 : Option (Grid 12) := box27686_16_gram351_run0Rows.map Grid.ofRows
private theorem box27686_16_gram351_run0_eq : (box27686_16_gram345_right.bind (run row27686Orientation.signs 12 0x9840849398408493847184a787a380a387a1a471a371a041)) = box27686_16_gram351_run0 := by decide +kernel

private theorem box27686_16_gram351_run : box27686_16_gram345_right.bind (run row27686Orientation.signs 12 0x9840849398408493847184a787a380a387a1a471a371a041) = box27686_16_gram351_run0 :=
  box27686_16_gram351_run0_eq

private def box27686_16_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram351_run0 0 0 1 7 (-103035995500933) false).map Grid.toRows)
private def box27686_16_gram351_left : Option (Grid 12) := box27686_16_gram351_leftRows.map Grid.ofRows
private theorem box27686_16_gram351_left_eq : splitChild? row27686Orientation.signs box27686_16_gram351_run0 0 0 1 7 (-103035995500933) false = box27686_16_gram351_left := by decide +kernel

private def box27686_16_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram351_run0 0 0 1 7 (-103035995500933) true).map Grid.toRows)
private def box27686_16_gram351_right : Option (Grid 12) := box27686_16_gram351_rightRows.map Grid.ofRows
private theorem box27686_16_gram351_right_eq : splitChild? row27686Orientation.signs box27686_16_gram351_run0 0 0 1 7 (-103035995500933) true = box27686_16_gram351_right := by decide +kernel

private def box27686_16_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram351_left.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a9a9b8b2a8b39752b6b26597a3ba93b573a940a9b8b7a8b2a8b375ba81b781a0515031b198b7948793b1939783908398738273527391738173809153719740b39880a387939873a273a341a041504140313270974087a3914375a154a1a471a37143717031))).map Grid.toRows)
private def box27686_16_gram352_run0 : Option (Grid 12) := box27686_16_gram352_run0Rows.map Grid.ofRows
private theorem box27686_16_gram352_run0_eq : (box27686_16_gram351_left.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a9a9b8b2a8b39752b6b26597a3ba93b573a940a9b8b7a8b2a8b375ba81b781a0515031b198b7948793b1939783908398738273527391738173809153719740b39880a387939873a273a341a041504140313270974087a3914375a154a1a471a37143717031)) = box27686_16_gram352_run0 := by decide +kernel

private def box27686_16_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram352_run0.bind (run row27686Orientation.signs 23 0xb253b562b352b532b3a9a9b8b2a8b39752b6b26597a3ba93b573a940a9b8b7a8b2a8b375ba81b781a0515031b198))).map Grid.toRows)
private def box27686_16_gram352_run32 : Option (Grid 12) := box27686_16_gram352_run32Rows.map Grid.ofRows
private theorem box27686_16_gram352_run32_eq : (box27686_16_gram352_run0.bind (run row27686Orientation.signs 23 0xb253b562b352b532b3a9a9b8b2a8b39752b6b26597a3ba93b573a940a9b8b7a8b2a8b375ba81b781a0515031b198)) = box27686_16_gram352_run32 := by decide +kernel

private theorem box27686_16_gram352_run : box27686_16_gram351_left.bind (run row27686Orientation.signs 55 0xb253b562b352b532b3a9a9b8b2a8b39752b6b26597a3ba93b573a940a9b8b7a8b2a8b375ba81b781a0515031b198b7948793b1939783908398738273527391738173809153719740b39880a387939873a273a341a041504140313270974087a3914375a154a1a471a37143717031) = box27686_16_gram352_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xb253b562b352b532b3a9a9b8b2a8b39752b6b26597a3ba93b573a940a9b8b7a8b2a8b375ba81b781a0515031b198b7948793b1939783908398738273527391738173809153719740b39880a387939873a273a341a041504140313270974087a3914375a154a1a471a37143717031 box27686_16_gram352_run0_eq (box27686_16_gram352_run32_eq)

def box27686_16_gram352 : Tree 12 := .close 55 0xb253b562b352b532b3a9a9b8b2a8b39752b6b26597a3ba93b573a940a9b8b7a8b2a8b375ba81b781a0515031b198b7948793b1939783908398738273527391738173809153719740b39880a387939873a273a341a041504140313270974087a3914375a154a1a471a37143717031
private theorem box27686_16_gram352_checked : box27686_16_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram351_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram352_run (by decide +kernel)

private def box27686_16_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram351_right.bind (run row27686Orientation.signs 32 0x926592a3a953967196b895b661a5b5739753a653b792769263529671862132a086b996b895b661a5b265b79492a3b573a2738273527321739753a653b79276926352763232a086b996b895b6961086b996b8b26592a390a3b573a273862132a09140961086b996b861a5b794a273827352732173a653b79263526052862192a032a0a9409740961086b996b861a5b26592a390a3b573a273827352732173a65363526052862132a0a940961086b961a5a675b79490a3a273827352732173a65363526052763232a0a9409740961061a590a3b783a27352738173a65363526052a051503132a0a940b39890a3879398739573a273527391735371a05150415031a9409740632075a390a3605254715371a041503140313270a940a67587a3a9835273a07375a1a471a371537143717031))).map Grid.toRows)
private def box27686_16_gram353_run0 : Option (Grid 12) := box27686_16_gram353_run0Rows.map Grid.ofRows
private theorem box27686_16_gram353_run0_eq : (box27686_16_gram351_right.bind (run row27686Orientation.signs 32 0x926592a3a953967196b895b661a5b5739753a653b792769263529671862132a086b996b895b661a5b265b79492a3b573a2738273527321739753a653b79276926352763232a086b996b895b6961086b996b8b26592a390a3b573a273862132a09140961086b996b861a5b794a273827352732173a653b79263526052862192a032a0a9409740961086b996b861a5b26592a390a3b573a273827352732173a65363526052862132a0a940961086b961a5a675b79490a3a273827352732173a65363526052763232a0a9409740961061a590a3b783a27352738173a65363526052a051503132a0a940b39890a3879398739573a273527391735371a05150415031a9409740632075a390a3605254715371a041503140313270a940a67587a3a9835273a07375a1a471a371537143717031)) = box27686_16_gram353_run0 := by decide +kernel

private def box27686_16_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram353_run0.bind (run row27686Orientation.signs 32 0x926592a3a953967196b895b661a5b5739753a653b792769263529671862132a086b996b895b661a5b265b79492a3b573a2738273527321739753a653b79276926352763232a086b996b895b6961086b996b8b26592a390a3b573a273862132a09140961086b996b861a5b794a273827352732173a653b79263526052862192a032a0a9409740961086b996b861a5b26592a390a3b573a273827352732173a65363526052862132a0a940961086b961a5a675b79490a3a273827352732173a65363526052763232a0a9409740961061a590a3b783a27352738173a65363526052a051503132a0a940b39890a387939873))).map Grid.toRows)
private def box27686_16_gram353_run32 : Option (Grid 12) := box27686_16_gram353_run32Rows.map Grid.ofRows
private theorem box27686_16_gram353_run32_eq : (box27686_16_gram353_run0.bind (run row27686Orientation.signs 32 0x926592a3a953967196b895b661a5b5739753a653b792769263529671862132a086b996b895b661a5b265b79492a3b573a2738273527321739753a653b79276926352763232a086b996b895b6961086b996b8b26592a390a3b573a273862132a09140961086b996b861a5b794a273827352732173a653b79263526052862192a032a0a9409740961086b996b861a5b26592a390a3b573a273827352732173a65363526052862132a0a940961086b961a5a675b79490a3a273827352732173a65363526052763232a0a9409740961061a590a3b783a27352738173a65363526052a051503132a0a940b39890a387939873)) = box27686_16_gram353_run32 := by decide +kernel

private def box27686_16_gram353_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram353_run32.bind (run row27686Orientation.signs 32 0x926592a3a953967196b895b661a5b5739753a653b792769263529671862132a086b996b895b661a5b265b79492a3b573a2738273527321739753a653b79276926352763232a086b996b895b6961086b996b8b26592a390a3b573a273862132a09140961086b996b861a5b794a273827352732173a653b79263526052862192a032a0a9409740961086b996b861a5b26592a390a3b573a273827352732173a65363526052862132a0a940961086b961a5))).map Grid.toRows)
private def box27686_16_gram353_run64 : Option (Grid 12) := box27686_16_gram353_run64Rows.map Grid.ofRows
private theorem box27686_16_gram353_run64_eq : (box27686_16_gram353_run32.bind (run row27686Orientation.signs 32 0x926592a3a953967196b895b661a5b5739753a653b792769263529671862132a086b996b895b661a5b265b79492a3b573a2738273527321739753a653b79276926352763232a086b996b895b6961086b996b8b26592a390a3b573a273862132a09140961086b996b861a5b794a273827352732173a653b79263526052862192a032a0a9409740961086b996b861a5b26592a390a3b573a273827352732173a65363526052862132a0a940961086b961a5)) = box27686_16_gram353_run64 := by decide +kernel

private def box27686_16_gram353_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram353_run64.bind (run row27686Orientation.signs 32 0x926592a3a953967196b895b661a5b5739753a653b792769263529671862132a086b996b895b661a5b265b79492a3b573a2738273527321739753a653b79276926352763232a086b996b895b6961086b996b8b26592a390a3b573a273862132a09140961086b996b861a5b794a2738273))).map Grid.toRows)
private def box27686_16_gram353_run96 : Option (Grid 12) := box27686_16_gram353_run96Rows.map Grid.ofRows
private theorem box27686_16_gram353_run96_eq : (box27686_16_gram353_run64.bind (run row27686Orientation.signs 32 0x926592a3a953967196b895b661a5b5739753a653b792769263529671862132a086b996b895b661a5b265b79492a3b573a2738273527321739753a653b79276926352763232a086b996b895b6961086b996b8b26592a390a3b573a273862132a09140961086b996b861a5b794a2738273)) = box27686_16_gram353_run96 := by decide +kernel

private def box27686_16_gram353_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram353_run96.bind (run row27686Orientation.signs 24 0x926592a3a953967196b895b661a5b5739753a653b792769263529671862132a086b996b895b661a5b265b79492a3b573))).map Grid.toRows)
private def box27686_16_gram353_run128 : Option (Grid 12) := box27686_16_gram353_run128Rows.map Grid.ofRows
private theorem box27686_16_gram353_run128_eq : (box27686_16_gram353_run96.bind (run row27686Orientation.signs 24 0x926592a3a953967196b895b661a5b5739753a653b792769263529671862132a086b996b895b661a5b265b79492a3b573)) = box27686_16_gram353_run128 := by decide +kernel

private theorem box27686_16_gram353_run : box27686_16_gram351_right.bind (run row27686Orientation.signs 152 0x926592a3a953967196b895b661a5b5739753a653b792769263529671862132a086b996b895b661a5b265b79492a3b573a2738273527321739753a653b79276926352763232a086b996b895b6961086b996b8b26592a390a3b573a273862132a09140961086b996b861a5b794a273827352732173a653b79263526052862192a032a0a9409740961086b996b861a5b26592a390a3b573a273827352732173a65363526052862132a0a940961086b961a5a675b79490a3a273827352732173a65363526052763232a0a9409740961061a590a3b783a27352738173a65363526052a051503132a0a940b39890a3879398739573a273527391735371a05150415031a9409740632075a390a3605254715371a041503140313270a940a67587a3a9835273a07375a1a471a371537143717031) = box27686_16_gram353_run128 :=
  run_from_eq row27686Orientation.signs 32 120 0x926592a3a953967196b895b661a5b5739753a653b792769263529671862132a086b996b895b661a5b265b79492a3b573a2738273527321739753a653b79276926352763232a086b996b895b6961086b996b8b26592a390a3b573a273862132a09140961086b996b861a5b794a273827352732173a653b79263526052862192a032a0a9409740961086b996b861a5b26592a390a3b573a273827352732173a65363526052862132a0a940961086b961a5a675b79490a3a273827352732173a65363526052763232a0a9409740961061a590a3b783a27352738173a65363526052a051503132a0a940b39890a3879398739573a273527391735371a05150415031a9409740632075a390a3605254715371a041503140313270a940a67587a3a9835273a07375a1a471a371537143717031 box27686_16_gram353_run0_eq (run_from_eq row27686Orientation.signs 32 88 0x926592a3a953967196b895b661a5b5739753a653b792769263529671862132a086b996b895b661a5b265b79492a3b573a2738273527321739753a653b79276926352763232a086b996b895b6961086b996b8b26592a390a3b573a273862132a09140961086b996b861a5b794a273827352732173a653b79263526052862192a032a0a9409740961086b996b861a5b26592a390a3b573a273827352732173a65363526052862132a0a940961086b961a5a675b79490a3a273827352732173a65363526052763232a0a9409740961061a590a3b783a27352738173a65363526052a051503132a0a940b39890a387939873 box27686_16_gram353_run32_eq (run_from_eq row27686Orientation.signs 32 56 0x926592a3a953967196b895b661a5b5739753a653b792769263529671862132a086b996b895b661a5b265b79492a3b573a2738273527321739753a653b79276926352763232a086b996b895b6961086b996b8b26592a390a3b573a273862132a09140961086b996b861a5b794a273827352732173a653b79263526052862192a032a0a9409740961086b996b861a5b26592a390a3b573a273827352732173a65363526052862132a0a940961086b961a5 box27686_16_gram353_run64_eq (run_from_eq row27686Orientation.signs 32 24 0x926592a3a953967196b895b661a5b5739753a653b792769263529671862132a086b996b895b661a5b265b79492a3b573a2738273527321739753a653b79276926352763232a086b996b895b6961086b996b8b26592a390a3b573a273862132a09140961086b996b861a5b794a2738273 box27686_16_gram353_run96_eq (box27686_16_gram353_run128_eq))))

private def box27686_16_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram353_run128 0 0 3 7 (-13914979958023) false).map Grid.toRows)
private def box27686_16_gram353_left : Option (Grid 12) := box27686_16_gram353_leftRows.map Grid.ofRows
private theorem box27686_16_gram353_left_eq : splitChild? row27686Orientation.signs box27686_16_gram353_run128 0 0 3 7 (-13914979958023) false = box27686_16_gram353_left := by decide +kernel

private def box27686_16_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram353_run128 0 0 3 7 (-13914979958023) true).map Grid.toRows)
private def box27686_16_gram353_right : Option (Grid 12) := box27686_16_gram353_rightRows.map Grid.ofRows
private theorem box27686_16_gram353_right_eq : splitChild? row27686Orientation.signs box27686_16_gram353_run128 0 0 3 7 (-13914979958023) true = box27686_16_gram353_right := by decide +kernel

private def box27686_16_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram353_left.bind (run row27686Orientation.signs 1 0x9562))).map Grid.toRows)
private def box27686_16_gram354_run0 : Option (Grid 12) := box27686_16_gram354_run0Rows.map Grid.ofRows
private theorem box27686_16_gram354_run0_eq : (box27686_16_gram353_left.bind (run row27686Orientation.signs 1 0x9562)) = box27686_16_gram354_run0 := by decide +kernel

private theorem box27686_16_gram354_run : box27686_16_gram353_left.bind (run row27686Orientation.signs 1 0x9562) = box27686_16_gram354_run0 :=
  box27686_16_gram354_run0_eq

def box27686_16_gram354 : Tree 12 := .close 1 0x9562
private theorem box27686_16_gram354_checked : box27686_16_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram353_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram354_run (by decide +kernel)

private def box27686_16_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram353_right.bind (run row27686Orientation.signs 1 0x9562))).map Grid.toRows)
private def box27686_16_gram355_run0 : Option (Grid 12) := box27686_16_gram355_run0Rows.map Grid.ofRows
private theorem box27686_16_gram355_run0_eq : (box27686_16_gram353_right.bind (run row27686Orientation.signs 1 0x9562)) = box27686_16_gram355_run0 := by decide +kernel

private theorem box27686_16_gram355_run : box27686_16_gram353_right.bind (run row27686Orientation.signs 1 0x9562) = box27686_16_gram355_run0 :=
  box27686_16_gram355_run0_eq

def box27686_16_gram355 : Tree 12 := .close 1 0x9562
private theorem box27686_16_gram355_checked : box27686_16_gram355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram353_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram355_run (by decide +kernel)

def box27686_16_gram353 : Tree 12 := .split 152 0x926592a3a953967196b895b661a5b5739753a653b792769263529671862132a086b996b895b661a5b265b79492a3b573a2738273527321739753a653b79276926352763232a086b996b895b6961086b996b8b26592a390a3b573a273862132a09140961086b996b861a5b794a273827352732173a653b79263526052862192a032a0a9409740961086b996b861a5b26592a390a3b573a273827352732173a65363526052862132a0a940961086b961a5a675b79490a3a273827352732173a65363526052763232a0a9409740961061a590a3b783a27352738173a65363526052a051503132a0a940b39890a3879398739573a273527391735371a05150415031a9409740632075a390a3605254715371a041503140313270a940a67587a3a9835273a07375a1a471a371537143717031 3 7 (-13914979958023) box27686_16_gram354 box27686_16_gram355
private theorem box27686_16_gram353_checked : box27686_16_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram351_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram353_run box27686_16_gram353_left_eq box27686_16_gram353_right_eq box27686_16_gram354_checked box27686_16_gram355_checked

def box27686_16_gram351 : Tree 12 := .split 12 0x9840849398408493847184a787a380a387a1a471a371a041 1 7 (-103035995500933) box27686_16_gram352 box27686_16_gram353
private theorem box27686_16_gram351_checked : box27686_16_gram351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram345_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram351_run box27686_16_gram351_left_eq box27686_16_gram351_right_eq box27686_16_gram352_checked box27686_16_gram353_checked

def box27686_16_gram345 : Tree 12 := .split 2 0x32707031 1 10 (149210258988269) box27686_16_gram346 box27686_16_gram351
private theorem box27686_16_gram345_checked : box27686_16_gram345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram337_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram345_run box27686_16_gram345_left_eq box27686_16_gram345_right_eq box27686_16_gram346_checked box27686_16_gram351_checked

def box27686_16_gram337 : Tree 12 := .split 0 0x0 3 7 (-19883711533846) box27686_16_gram338 box27686_16_gram345
theorem box27686_16_gram337_checked : box27686_16_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram325_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram337_run box27686_16_gram337_left_eq box27686_16_gram337_right_eq box27686_16_gram338_checked box27686_16_gram345_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
