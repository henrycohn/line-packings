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
private def box27686_8_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram242_right.bind (run row27686Orientation.signs 5 0x437575a354a1a471a351))).map Grid.toRows)
private def box27686_8_gram312_run0 : Option (Grid 12) := box27686_8_gram312_run0Rows.map Grid.ofRows
private theorem box27686_8_gram312_run0_eq : (box27686_8_gram242_right.bind (run row27686Orientation.signs 5 0x437575a354a1a471a351)) = box27686_8_gram312_run0 := by decide +kernel

private theorem box27686_8_gram312_run : box27686_8_gram242_right.bind (run row27686Orientation.signs 5 0x437575a354a1a471a351) = box27686_8_gram312_run0 :=
  box27686_8_gram312_run0_eq

private def box27686_8_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram312_run0 0 0 3 7 (-11435552781389) false).map Grid.toRows)
private def box27686_8_gram312_left : Option (Grid 12) := box27686_8_gram312_leftRows.map Grid.ofRows
private theorem box27686_8_gram312_left_eq : splitChild? row27686Orientation.signs box27686_8_gram312_run0 0 0 3 7 (-11435552781389) false = box27686_8_gram312_left := by decide +kernel

private def box27686_8_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram312_run0 0 0 3 7 (-11435552781389) true).map Grid.toRows)
private def box27686_8_gram312_right : Option (Grid 12) := box27686_8_gram312_rightRows.map Grid.ofRows
private theorem box27686_8_gram312_right_eq : splitChild? row27686Orientation.signs box27686_8_gram312_run0 0 0 3 7 (-11435552781389) true = box27686_8_gram312_right := by decide +kernel

private def box27686_8_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram312_left.bind (run row27686Orientation.signs 11 0x954191434371a0313270923075a371a37032a3717031))).map Grid.toRows)
private def box27686_8_gram313_run0 : Option (Grid 12) := box27686_8_gram313_run0Rows.map Grid.ofRows
private theorem box27686_8_gram313_run0_eq : (box27686_8_gram312_left.bind (run row27686Orientation.signs 11 0x954191434371a0313270923075a371a37032a3717031)) = box27686_8_gram313_run0 := by decide +kernel

private theorem box27686_8_gram313_run : box27686_8_gram312_left.bind (run row27686Orientation.signs 11 0x954191434371a0313270923075a371a37032a3717031) = box27686_8_gram313_run0 :=
  box27686_8_gram313_run0_eq

private def box27686_8_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram313_run0 0 0 1 7 (-93635030731092) false).map Grid.toRows)
private def box27686_8_gram313_left : Option (Grid 12) := box27686_8_gram313_leftRows.map Grid.ofRows
private theorem box27686_8_gram313_left_eq : splitChild? row27686Orientation.signs box27686_8_gram313_run0 0 0 1 7 (-93635030731092) false = box27686_8_gram313_left := by decide +kernel

private def box27686_8_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram313_run0 0 0 1 7 (-93635030731092) true).map Grid.toRows)
private def box27686_8_gram313_right : Option (Grid 12) := box27686_8_gram313_rightRows.map Grid.ofRows
private theorem box27686_8_gram313_right_eq : splitChild? row27686Orientation.signs box27686_8_gram313_run0 0 0 1 7 (-93635030731092) true = box27686_8_gram313_right := by decide +kernel

private def box27686_8_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram313_left.bind (run row27686Orientation.signs 10 0x98714031974087a39143a3714371974173417031))).map Grid.toRows)
private def box27686_8_gram314_run0 : Option (Grid 12) := box27686_8_gram314_run0Rows.map Grid.ofRows
private theorem box27686_8_gram314_run0_eq : (box27686_8_gram313_left.bind (run row27686Orientation.signs 10 0x98714031974087a39143a3714371974173417031)) = box27686_8_gram314_run0 := by decide +kernel

private theorem box27686_8_gram314_run : box27686_8_gram313_left.bind (run row27686Orientation.signs 10 0x98714031974087a39143a3714371974173417031) = box27686_8_gram314_run0 :=
  box27686_8_gram314_run0_eq

private def box27686_8_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram314_run0 0 0 1 10 (173572168711935) false).map Grid.toRows)
private def box27686_8_gram314_left : Option (Grid 12) := box27686_8_gram314_leftRows.map Grid.ofRows
private theorem box27686_8_gram314_left_eq : splitChild? row27686Orientation.signs box27686_8_gram314_run0 0 0 1 10 (173572168711935) false = box27686_8_gram314_left := by decide +kernel

private def box27686_8_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram314_run0 0 0 1 10 (173572168711935) true).map Grid.toRows)
private def box27686_8_gram314_right : Option (Grid 12) := box27686_8_gram314_rightRows.map Grid.ofRows
private theorem box27686_8_gram314_right_eq : splitChild? row27686Orientation.signs box27686_8_gram314_run0 0 0 1 10 (173572168711935) true = box27686_8_gram314_right := by decide +kernel

private def box27686_8_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram314_left.bind (run row27686Orientation.signs 4 0x9731914075a1a031))).map Grid.toRows)
private def box27686_8_gram315_run0 : Option (Grid 12) := box27686_8_gram315_run0Rows.map Grid.ofRows
private theorem box27686_8_gram315_run0_eq : (box27686_8_gram314_left.bind (run row27686Orientation.signs 4 0x9731914075a1a031)) = box27686_8_gram315_run0 := by decide +kernel

private theorem box27686_8_gram315_run : box27686_8_gram314_left.bind (run row27686Orientation.signs 4 0x9731914075a1a031) = box27686_8_gram315_run0 :=
  box27686_8_gram315_run0_eq

private def box27686_8_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram315_run0 0 0 3 7 (-21787058814594) false).map Grid.toRows)
private def box27686_8_gram315_left : Option (Grid 12) := box27686_8_gram315_leftRows.map Grid.ofRows
private theorem box27686_8_gram315_left_eq : splitChild? row27686Orientation.signs box27686_8_gram315_run0 0 0 3 7 (-21787058814594) false = box27686_8_gram315_left := by decide +kernel

private def box27686_8_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram315_run0 0 0 3 7 (-21787058814594) true).map Grid.toRows)
private def box27686_8_gram315_right : Option (Grid 12) := box27686_8_gram315_rightRows.map Grid.ofRows
private theorem box27686_8_gram315_right_eq : splitChild? row27686Orientation.signs box27686_8_gram315_run0 0 0 3 7 (-21787058814594) true = box27686_8_gram315_right := by decide +kernel

private def box27686_8_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram315_left.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a2735273b78132a0b7a8b3989873a2733270974087a38793b193a073a37153717031))).map Grid.toRows)
private def box27686_8_gram316_run0 : Option (Grid 12) := box27686_8_gram316_run0Rows.map Grid.ofRows
private theorem box27686_8_gram316_run0_eq : (box27686_8_gram315_left.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a2735273b78132a0b7a8b3989873a2733270974087a38793b193a073a37153717031)) = box27686_8_gram316_run0 := by decide +kernel

private theorem box27686_8_gram316_run : box27686_8_gram315_left.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a2735273b78132a0b7a8b3989873a2733270974087a38793b193a073a37153717031) = box27686_8_gram316_run0 :=
  box27686_8_gram316_run0_eq

def box27686_8_gram316 : Tree 12 := .close 20 0x52b6b2a3b573a2735273b78132a0b7a8b3989873a2733270974087a38793b193a073a37153717031
private theorem box27686_8_gram316_checked : box27686_8_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram315_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram316_run (by decide +kernel)

private def box27686_8_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram315_right.bind (run row27686Orientation.signs 27 0x52b6b2a3b573a2735273ba81b78132a0b398b198b7948793b19397839873a2739173817332709740b39887a387939873a073a3717031))).map Grid.toRows)
private def box27686_8_gram317_run0 : Option (Grid 12) := box27686_8_gram317_run0Rows.map Grid.ofRows
private theorem box27686_8_gram317_run0_eq : (box27686_8_gram315_right.bind (run row27686Orientation.signs 27 0x52b6b2a3b573a2735273ba81b78132a0b398b198b7948793b19397839873a2739173817332709740b39887a387939873a073a3717031)) = box27686_8_gram317_run0 := by decide +kernel

private theorem box27686_8_gram317_run : box27686_8_gram315_right.bind (run row27686Orientation.signs 27 0x52b6b2a3b573a2735273ba81b78132a0b398b198b7948793b19397839873a2739173817332709740b39887a387939873a073a3717031) = box27686_8_gram317_run0 :=
  box27686_8_gram317_run0_eq

def box27686_8_gram317 : Tree 12 := .close 27 0x52b6b2a3b573a2735273ba81b78132a0b398b198b7948793b19397839873a2739173817332709740b39887a387939873a073a3717031
private theorem box27686_8_gram317_checked : box27686_8_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram315_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram317_run (by decide +kernel)

def box27686_8_gram315 : Tree 12 := .split 4 0x9731914075a1a031 3 7 (-21787058814594) box27686_8_gram316 box27686_8_gram317
private theorem box27686_8_gram315_checked : box27686_8_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram314_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram315_run box27686_8_gram315_left_eq box27686_8_gram315_right_eq box27686_8_gram316_checked box27686_8_gram317_checked

private def box27686_8_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram314_right.bind (run row27686Orientation.signs 1 0x71a3))).map Grid.toRows)
private def box27686_8_gram318_run0 : Option (Grid 12) := box27686_8_gram318_run0Rows.map Grid.ofRows
private theorem box27686_8_gram318_run0_eq : (box27686_8_gram314_right.bind (run row27686Orientation.signs 1 0x71a3)) = box27686_8_gram318_run0 := by decide +kernel

private theorem box27686_8_gram318_run : box27686_8_gram314_right.bind (run row27686Orientation.signs 1 0x71a3) = box27686_8_gram318_run0 :=
  box27686_8_gram318_run0_eq

def box27686_8_gram318 : Tree 12 := .close 1 0x71a3
private theorem box27686_8_gram318_checked : box27686_8_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram314_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram318_run (by decide +kernel)

def box27686_8_gram314 : Tree 12 := .split 10 0x98714031974087a39143a3714371974173417031 1 10 (173572168711935) box27686_8_gram315 box27686_8_gram318
private theorem box27686_8_gram314_checked : box27686_8_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram313_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram314_run box27686_8_gram314_left_eq box27686_8_gram314_right_eq box27686_8_gram315_checked box27686_8_gram318_checked

private def box27686_8_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram313_right.bind (run row27686Orientation.signs 32 0x76a3a6937693a673a95396726372976295627691967196b861a532a0a69086b996b896718621213086b961a5a67592a390a39573a27382732173a653769263526052763282a1967132a0974061a5a67592a3a27352732173a6537692635276327032973192a032a0a940984097409140961061a592a390a3a2735273a65363527032804132a0a940632090a38493a27352736052974132a0a9409840914090a380a350a38493a2735273a073a4718471a931a03170315031403132a08430981087a375a380a3a983a273a173a0739143a3715371437173417031))).map Grid.toRows)
private def box27686_8_gram319_run0 : Option (Grid 12) := box27686_8_gram319_run0Rows.map Grid.ofRows
private theorem box27686_8_gram319_run0_eq : (box27686_8_gram313_right.bind (run row27686Orientation.signs 32 0x76a3a6937693a673a95396726372976295627691967196b861a532a0a69086b996b896718621213086b961a5a67592a390a39573a27382732173a653769263526052763282a1967132a0974061a5a67592a3a27352732173a6537692635276327032973192a032a0a940984097409140961061a592a390a3a2735273a65363527032804132a0a940632090a38493a27352736052974132a0a9409840914090a380a350a38493a2735273a073a4718471a931a03170315031403132a08430981087a375a380a3a983a273a173a0739143a3715371437173417031)) = box27686_8_gram319_run0 := by decide +kernel

private def box27686_8_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram319_run0.bind (run row27686Orientation.signs 32 0x76a3a6937693a673a95396726372976295627691967196b861a532a0a69086b996b896718621213086b961a5a67592a390a39573a27382732173a653769263526052763282a1967132a0974061a5a67592a3a27352732173a6537692635276327032973192a032a0a940984097409140961061a592a390a3a2735273a65363527032804132a0a940632090a38493a27352736052974132a0a940))).map Grid.toRows)
private def box27686_8_gram319_run32 : Option (Grid 12) := box27686_8_gram319_run32Rows.map Grid.ofRows
private theorem box27686_8_gram319_run32_eq : (box27686_8_gram319_run0.bind (run row27686Orientation.signs 32 0x76a3a6937693a673a95396726372976295627691967196b861a532a0a69086b996b896718621213086b961a5a67592a390a39573a27382732173a653769263526052763282a1967132a0974061a5a67592a3a27352732173a6537692635276327032973192a032a0a940984097409140961061a592a390a3a2735273a65363527032804132a0a940632090a38493a27352736052974132a0a940)) = box27686_8_gram319_run32 := by decide +kernel

private def box27686_8_gram319_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram319_run32.bind (run row27686Orientation.signs 32 0x76a3a6937693a673a95396726372976295627691967196b861a532a0a69086b996b896718621213086b961a5a67592a390a39573a27382732173a653769263526052763282a1967132a0974061a5a67592a3a27352732173a653))).map Grid.toRows)
private def box27686_8_gram319_run64 : Option (Grid 12) := box27686_8_gram319_run64Rows.map Grid.ofRows
private theorem box27686_8_gram319_run64_eq : (box27686_8_gram319_run32.bind (run row27686Orientation.signs 32 0x76a3a6937693a673a95396726372976295627691967196b861a532a0a69086b996b896718621213086b961a5a67592a390a39573a27382732173a653769263526052763282a1967132a0974061a5a67592a3a27352732173a653)) = box27686_8_gram319_run64 := by decide +kernel

private def box27686_8_gram319_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram319_run64.bind (run row27686Orientation.signs 13 0x76a3a6937693a673a95396726372976295627691967196b861a5))).map Grid.toRows)
private def box27686_8_gram319_run96 : Option (Grid 12) := box27686_8_gram319_run96Rows.map Grid.ofRows
private theorem box27686_8_gram319_run96_eq : (box27686_8_gram319_run64.bind (run row27686Orientation.signs 13 0x76a3a6937693a673a95396726372976295627691967196b861a5)) = box27686_8_gram319_run96 := by decide +kernel

private theorem box27686_8_gram319_run : box27686_8_gram313_right.bind (run row27686Orientation.signs 109 0x76a3a6937693a673a95396726372976295627691967196b861a532a0a69086b996b896718621213086b961a5a67592a390a39573a27382732173a653769263526052763282a1967132a0974061a5a67592a3a27352732173a6537692635276327032973192a032a0a940984097409140961061a592a390a3a2735273a65363527032804132a0a940632090a38493a27352736052974132a0a9409840914090a380a350a38493a2735273a073a4718471a931a03170315031403132a08430981087a375a380a3a983a273a173a0739143a3715371437173417031) = box27686_8_gram319_run96 :=
  run_from_eq row27686Orientation.signs 32 77 0x76a3a6937693a673a95396726372976295627691967196b861a532a0a69086b996b896718621213086b961a5a67592a390a39573a27382732173a653769263526052763282a1967132a0974061a5a67592a3a27352732173a6537692635276327032973192a032a0a940984097409140961061a592a390a3a2735273a65363527032804132a0a940632090a38493a27352736052974132a0a9409840914090a380a350a38493a2735273a073a4718471a931a03170315031403132a08430981087a375a380a3a983a273a173a0739143a3715371437173417031 box27686_8_gram319_run0_eq (run_from_eq row27686Orientation.signs 32 45 0x76a3a6937693a673a95396726372976295627691967196b861a532a0a69086b996b896718621213086b961a5a67592a390a39573a27382732173a653769263526052763282a1967132a0974061a5a67592a3a27352732173a6537692635276327032973192a032a0a940984097409140961061a592a390a3a2735273a65363527032804132a0a940632090a38493a27352736052974132a0a940 box27686_8_gram319_run32_eq (run_from_eq row27686Orientation.signs 32 13 0x76a3a6937693a673a95396726372976295627691967196b861a532a0a69086b996b896718621213086b961a5a67592a390a39573a27382732173a653769263526052763282a1967132a0974061a5a67592a3a27352732173a653 box27686_8_gram319_run64_eq (box27686_8_gram319_run96_eq)))

def box27686_8_gram319 : Tree 12 := .close 109 0x76a3a6937693a673a95396726372976295627691967196b861a532a0a69086b996b896718621213086b961a5a67592a390a39573a27382732173a653769263526052763282a1967132a0974061a5a67592a3a27352732173a6537692635276327032973192a032a0a940984097409140961061a592a390a3a2735273a65363527032804132a0a940632090a38493a27352736052974132a0a9409840914090a380a350a38493a2735273a073a4718471a931a03170315031403132a08430981087a375a380a3a983a273a173a0739143a3715371437173417031
private theorem box27686_8_gram319_checked : box27686_8_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram313_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram319_run (by decide +kernel)

def box27686_8_gram313 : Tree 12 := .split 11 0x954191434371a0313270923075a371a37032a3717031 1 7 (-93635030731092) box27686_8_gram314 box27686_8_gram319
private theorem box27686_8_gram313_checked : box27686_8_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram312_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram313_run box27686_8_gram313_left_eq box27686_8_gram313_right_eq box27686_8_gram314_checked box27686_8_gram319_checked

private def box27686_8_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram312_right.bind (run row27686Orientation.signs 3 0x9541a93175a3))).map Grid.toRows)
private def box27686_8_gram320_run0 : Option (Grid 12) := box27686_8_gram320_run0Rows.map Grid.ofRows
private theorem box27686_8_gram320_run0_eq : (box27686_8_gram312_right.bind (run row27686Orientation.signs 3 0x9541a93175a3)) = box27686_8_gram320_run0 := by decide +kernel

private theorem box27686_8_gram320_run : box27686_8_gram312_right.bind (run row27686Orientation.signs 3 0x9541a93175a3) = box27686_8_gram320_run0 :=
  box27686_8_gram320_run0_eq

private def box27686_8_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram320_run0 0 0 1 7 (-88234466724836) false).map Grid.toRows)
private def box27686_8_gram320_left : Option (Grid 12) := box27686_8_gram320_leftRows.map Grid.ofRows
private theorem box27686_8_gram320_left_eq : splitChild? row27686Orientation.signs box27686_8_gram320_run0 0 0 1 7 (-88234466724836) false = box27686_8_gram320_left := by decide +kernel

private def box27686_8_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram320_run0 0 0 1 7 (-88234466724836) true).map Grid.toRows)
private def box27686_8_gram320_right : Option (Grid 12) := box27686_8_gram320_rightRows.map Grid.ofRows
private theorem box27686_8_gram320_right_eq : splitChild? row27686Orientation.signs box27686_8_gram320_run0 0 0 1 7 (-88234466724836) true = box27686_8_gram320_right := by decide +kernel

private def box27686_8_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram320_left.bind (run row27686Orientation.signs 6 0x914092304031507343717031))).map Grid.toRows)
private def box27686_8_gram321_run0 : Option (Grid 12) := box27686_8_gram321_run0Rows.map Grid.ofRows
private theorem box27686_8_gram321_run0_eq : (box27686_8_gram320_left.bind (run row27686Orientation.signs 6 0x914092304031507343717031)) = box27686_8_gram321_run0 := by decide +kernel

private theorem box27686_8_gram321_run : box27686_8_gram320_left.bind (run row27686Orientation.signs 6 0x914092304031507343717031) = box27686_8_gram321_run0 :=
  box27686_8_gram321_run0_eq

private def box27686_8_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram321_run0 0 0 1 10 (177576280376881) false).map Grid.toRows)
private def box27686_8_gram321_left : Option (Grid 12) := box27686_8_gram321_leftRows.map Grid.ofRows
private theorem box27686_8_gram321_left_eq : splitChild? row27686Orientation.signs box27686_8_gram321_run0 0 0 1 10 (177576280376881) false = box27686_8_gram321_left := by decide +kernel

private def box27686_8_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram321_run0 0 0 1 10 (177576280376881) true).map Grid.toRows)
private def box27686_8_gram321_right : Option (Grid 12) := box27686_8_gram321_rightRows.map Grid.ofRows
private theorem box27686_8_gram321_right_eq : splitChild? row27686Orientation.signs box27686_8_gram321_run0 0 0 1 10 (177576280376881) true = box27686_8_gram321_right := by decide +kernel

private def box27686_8_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram321_left.bind (run row27686Orientation.signs 10 0x98a38471a940a03184a787a387a1a471a051a341))).map Grid.toRows)
private def box27686_8_gram322_run0 : Option (Grid 12) := box27686_8_gram322_run0Rows.map Grid.ofRows
private theorem box27686_8_gram322_run0_eq : (box27686_8_gram321_left.bind (run row27686Orientation.signs 10 0x98a38471a940a03184a787a387a1a471a051a341)) = box27686_8_gram322_run0 := by decide +kernel

private theorem box27686_8_gram322_run : box27686_8_gram321_left.bind (run row27686Orientation.signs 10 0x98a38471a940a03184a787a387a1a471a051a341) = box27686_8_gram322_run0 :=
  box27686_8_gram322_run0_eq

private def box27686_8_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram322_run0 0 0 3 7 (613663746450) false).map Grid.toRows)
private def box27686_8_gram322_left : Option (Grid 12) := box27686_8_gram322_leftRows.map Grid.ofRows
private theorem box27686_8_gram322_left_eq : splitChild? row27686Orientation.signs box27686_8_gram322_run0 0 0 3 7 (613663746450) false = box27686_8_gram322_left := by decide +kernel

private def box27686_8_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram322_run0 0 0 3 7 (613663746450) true).map Grid.toRows)
private def box27686_8_gram322_right : Option (Grid 12) := box27686_8_gram322_rightRows.map Grid.ofRows
private theorem box27686_8_gram322_right_eq : splitChild? row27686Orientation.signs box27686_8_gram322_run0 0 0 3 7 (613663746450) true = box27686_8_gram322_right := by decide +kernel

private def box27686_8_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram322_left.bind (run row27686Orientation.signs 7 0x9840847187a380a3849391434371))).map Grid.toRows)
private def box27686_8_gram323_run0 : Option (Grid 12) := box27686_8_gram323_run0Rows.map Grid.ofRows
private theorem box27686_8_gram323_run0_eq : (box27686_8_gram322_left.bind (run row27686Orientation.signs 7 0x9840847187a380a3849391434371)) = box27686_8_gram323_run0 := by decide +kernel

private theorem box27686_8_gram323_run : box27686_8_gram322_left.bind (run row27686Orientation.signs 7 0x9840847187a380a3849391434371) = box27686_8_gram323_run0 :=
  box27686_8_gram323_run0_eq

private def box27686_8_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram323_run0 0 0 1 7 (-99956054524324) false).map Grid.toRows)
private def box27686_8_gram323_left : Option (Grid 12) := box27686_8_gram323_leftRows.map Grid.ofRows
private theorem box27686_8_gram323_left_eq : splitChild? row27686Orientation.signs box27686_8_gram323_run0 0 0 1 7 (-99956054524324) false = box27686_8_gram323_left := by decide +kernel

private def box27686_8_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram323_run0 0 0 1 7 (-99956054524324) true).map Grid.toRows)
private def box27686_8_gram323_right : Option (Grid 12) := box27686_8_gram323_rightRows.map Grid.ofRows
private theorem box27686_8_gram323_right_eq : splitChild? row27686Orientation.signs box27686_8_gram323_run0 0 0 1 7 (-99956054524324) true = box27686_8_gram323_right := by decide +kernel

private def box27686_8_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram323_left.bind (run row27686Orientation.signs 26 0xa15252b6b2a3ba83b573b398b794b78397839873a273527321735371874132709840974087a375a3849375a1a371437197417031))).map Grid.toRows)
private def box27686_8_gram324_run0 : Option (Grid 12) := box27686_8_gram324_run0Rows.map Grid.ofRows
private theorem box27686_8_gram324_run0_eq : (box27686_8_gram323_left.bind (run row27686Orientation.signs 26 0xa15252b6b2a3ba83b573b398b794b78397839873a273527321735371874132709840974087a375a3849375a1a371437197417031)) = box27686_8_gram324_run0 := by decide +kernel

private theorem box27686_8_gram324_run : box27686_8_gram323_left.bind (run row27686Orientation.signs 26 0xa15252b6b2a3ba83b573b398b794b78397839873a273527321735371874132709840974087a375a3849375a1a371437197417031) = box27686_8_gram324_run0 :=
  box27686_8_gram324_run0_eq

def box27686_8_gram324 : Tree 12 := .close 26 0xa15252b6b2a3ba83b573b398b794b78397839873a273527321735371874132709840974087a375a3849375a1a371437197417031
private theorem box27686_8_gram324_checked : box27686_8_gram324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram323_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram324_run (by decide +kernel)

private def box27686_8_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram323_right.bind (run row27686Orientation.signs 32 0x536232a063b996b8b37575a3a2735273b792862192a032a09610b39861a5a675b26592a390a39873b573a27382735273917381732173a6536352605282a15371a051503132a0a9409740b398b79475a390a38793b78397839873a2735273217363725371a03140313270a9409840974087a375a3a073807387a1a4718471a3715371437197417031))).map Grid.toRows)
private def box27686_8_gram325_run0 : Option (Grid 12) := box27686_8_gram325_run0Rows.map Grid.ofRows
private theorem box27686_8_gram325_run0_eq : (box27686_8_gram323_right.bind (run row27686Orientation.signs 32 0x536232a063b996b8b37575a3a2735273b792862192a032a09610b39861a5a675b26592a390a39873b573a27382735273917381732173a6536352605282a15371a051503132a0a9409740b398b79475a390a38793b78397839873a2735273217363725371a03140313270a9409840974087a375a3a073807387a1a4718471a3715371437197417031)) = box27686_8_gram325_run0 := by decide +kernel

private def box27686_8_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram325_run0.bind (run row27686Orientation.signs 32 0x536232a063b996b8b37575a3a2735273b792862192a032a09610b39861a5a675b26592a390a39873b573a27382735273917381732173a6536352605282a15371a051503132a0a940))).map Grid.toRows)
private def box27686_8_gram325_run32 : Option (Grid 12) := box27686_8_gram325_run32Rows.map Grid.ofRows
private theorem box27686_8_gram325_run32_eq : (box27686_8_gram325_run0.bind (run row27686Orientation.signs 32 0x536232a063b996b8b37575a3a2735273b792862192a032a09610b39861a5a675b26592a390a39873b573a27382735273917381732173a6536352605282a15371a051503132a0a940)) = box27686_8_gram325_run32 := by decide +kernel

private def box27686_8_gram325_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram325_run32.bind (run row27686Orientation.signs 4 0x536232a063b996b8))).map Grid.toRows)
private def box27686_8_gram325_run64 : Option (Grid 12) := box27686_8_gram325_run64Rows.map Grid.ofRows
private theorem box27686_8_gram325_run64_eq : (box27686_8_gram325_run32.bind (run row27686Orientation.signs 4 0x536232a063b996b8)) = box27686_8_gram325_run64 := by decide +kernel

private theorem box27686_8_gram325_run : box27686_8_gram323_right.bind (run row27686Orientation.signs 68 0x536232a063b996b8b37575a3a2735273b792862192a032a09610b39861a5a675b26592a390a39873b573a27382735273917381732173a6536352605282a15371a051503132a0a9409740b398b79475a390a38793b78397839873a2735273217363725371a03140313270a9409840974087a375a3a073807387a1a4718471a3715371437197417031) = box27686_8_gram325_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x536232a063b996b8b37575a3a2735273b792862192a032a09610b39861a5a675b26592a390a39873b573a27382735273917381732173a6536352605282a15371a051503132a0a9409740b398b79475a390a38793b78397839873a2735273217363725371a03140313270a9409840974087a375a3a073807387a1a4718471a3715371437197417031 box27686_8_gram325_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x536232a063b996b8b37575a3a2735273b792862192a032a09610b39861a5a675b26592a390a39873b573a27382735273917381732173a6536352605282a15371a051503132a0a940 box27686_8_gram325_run32_eq (box27686_8_gram325_run64_eq))

def box27686_8_gram325 : Tree 12 := .close 68 0x536232a063b996b8b37575a3a2735273b792862192a032a09610b39861a5a675b26592a390a39873b573a27382735273917381732173a6536352605282a15371a051503132a0a9409740b398b79475a390a38793b78397839873a2735273217363725371a03140313270a9409840974087a375a3a073807387a1a4718471a3715371437197417031
private theorem box27686_8_gram325_checked : box27686_8_gram325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram323_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram325_run (by decide +kernel)

def box27686_8_gram323 : Tree 12 := .split 7 0x9840847187a380a3849391434371 1 7 (-99956054524324) box27686_8_gram324 box27686_8_gram325
private theorem box27686_8_gram323_checked : box27686_8_gram323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram322_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram323_run box27686_8_gram323_left_eq box27686_8_gram323_right_eq box27686_8_gram324_checked box27686_8_gram325_checked

private def box27686_8_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram322_right.bind (run row27686Orientation.signs 8 0x984084938073984087a3849380737031))).map Grid.toRows)
private def box27686_8_gram326_run0 : Option (Grid 12) := box27686_8_gram326_run0Rows.map Grid.ofRows
private theorem box27686_8_gram326_run0_eq : (box27686_8_gram322_right.bind (run row27686Orientation.signs 8 0x984084938073984087a3849380737031)) = box27686_8_gram326_run0 := by decide +kernel

private theorem box27686_8_gram326_run : box27686_8_gram322_right.bind (run row27686Orientation.signs 8 0x984084938073984087a3849380737031) = box27686_8_gram326_run0 :=
  box27686_8_gram326_run0_eq

private def box27686_8_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram326_run0 0 0 1 7 (-99956054524324) false).map Grid.toRows)
private def box27686_8_gram326_left : Option (Grid 12) := box27686_8_gram326_leftRows.map Grid.ofRows
private theorem box27686_8_gram326_left_eq : splitChild? row27686Orientation.signs box27686_8_gram326_run0 0 0 1 7 (-99956054524324) false = box27686_8_gram326_left := by decide +kernel

private def box27686_8_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram326_run0 0 0 1 7 (-99956054524324) true).map Grid.toRows)
private def box27686_8_gram326_right : Option (Grid 12) := box27686_8_gram326_rightRows.map Grid.ofRows
private theorem box27686_8_gram326_right_eq : splitChild? row27686Orientation.signs box27686_8_gram326_run0 0 0 1 7 (-99956054524324) true = box27686_8_gram326_right := by decide +kernel

private def box27686_8_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram326_left.bind (run row27686Orientation.signs 32 0xb753b562b732b781b7a8b2a8b19852b6b265b2a3b193b57382739173ba32b7a8b39852b6b375b265b2a38793b7839873b573ba329740b398b2658793b7839873b5735273817390739740b398b79487a375a38793b78397839873a273907353718741a34140313270974087a3849375a1a4718471a371437197417031))).map Grid.toRows)
private def box27686_8_gram327_run0 : Option (Grid 12) := box27686_8_gram327_run0Rows.map Grid.ofRows
private theorem box27686_8_gram327_run0_eq : (box27686_8_gram326_left.bind (run row27686Orientation.signs 32 0xb753b562b732b781b7a8b2a8b19852b6b265b2a3b193b57382739173ba32b7a8b39852b6b375b265b2a38793b7839873b573ba329740b398b2658793b7839873b5735273817390739740b398b79487a375a38793b78397839873a273907353718741a34140313270974087a3849375a1a4718471a371437197417031)) = box27686_8_gram327_run0 := by decide +kernel

private def box27686_8_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram327_run0.bind (run row27686Orientation.signs 30 0xb753b562b732b781b7a8b2a8b19852b6b265b2a3b193b57382739173ba32b7a8b39852b6b375b265b2a38793b7839873b573ba329740b398b2658793))).map Grid.toRows)
private def box27686_8_gram327_run32 : Option (Grid 12) := box27686_8_gram327_run32Rows.map Grid.ofRows
private theorem box27686_8_gram327_run32_eq : (box27686_8_gram327_run0.bind (run row27686Orientation.signs 30 0xb753b562b732b781b7a8b2a8b19852b6b265b2a3b193b57382739173ba32b7a8b39852b6b375b265b2a38793b7839873b573ba329740b398b2658793)) = box27686_8_gram327_run32 := by decide +kernel

private theorem box27686_8_gram327_run : box27686_8_gram326_left.bind (run row27686Orientation.signs 62 0xb753b562b732b781b7a8b2a8b19852b6b265b2a3b193b57382739173ba32b7a8b39852b6b375b265b2a38793b7839873b573ba329740b398b2658793b7839873b5735273817390739740b398b79487a375a38793b78397839873a273907353718741a34140313270974087a3849375a1a4718471a371437197417031) = box27686_8_gram327_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xb753b562b732b781b7a8b2a8b19852b6b265b2a3b193b57382739173ba32b7a8b39852b6b375b265b2a38793b7839873b573ba329740b398b2658793b7839873b5735273817390739740b398b79487a375a38793b78397839873a273907353718741a34140313270974087a3849375a1a4718471a371437197417031 box27686_8_gram327_run0_eq (box27686_8_gram327_run32_eq)

def box27686_8_gram327 : Tree 12 := .close 62 0xb753b562b732b781b7a8b2a8b19852b6b265b2a3b193b57382739173ba32b7a8b39852b6b375b265b2a38793b7839873b573ba329740b398b2658793b7839873b5735273817390739740b398b79487a375a38793b78397839873a273907353718741a34140313270974087a3849375a1a4718471a371437197417031
private theorem box27686_8_gram327_checked : box27686_8_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram326_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram327_run (by decide +kernel)

private def box27686_8_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram326_right.bind (run row27686Orientation.signs 32 0x64939673769264926472637297627691967196b861a592a376929671a6514231a621862192a042a032a0a940914086b996b861a592a390a39671a651a6218621a940914061a5a67575a390a3a2738273217376a2a0515031a62132a061a59873a2732173a653635282a1537132a09740632090a397839873a27352732173605232a0a9409740a67587a375a3a983a2735273a0735371a3414031327097a3914375a1a471a371637143717031))).map Grid.toRows)
private def box27686_8_gram328_run0 : Option (Grid 12) := box27686_8_gram328_run0Rows.map Grid.ofRows
private theorem box27686_8_gram328_run0_eq : (box27686_8_gram326_right.bind (run row27686Orientation.signs 32 0x64939673769264926472637297627691967196b861a592a376929671a6514231a621862192a042a032a0a940914086b996b861a592a390a39671a651a6218621a940914061a5a67575a390a3a2738273217376a2a0515031a62132a061a59873a2732173a653635282a1537132a09740632090a397839873a27352732173605232a0a9409740a67587a375a3a983a2735273a0735371a3414031327097a3914375a1a471a371637143717031)) = box27686_8_gram328_run0 := by decide +kernel

private def box27686_8_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram328_run0.bind (run row27686Orientation.signs 32 0x64939673769264926472637297627691967196b861a592a376929671a6514231a621862192a042a032a0a940914086b996b861a592a390a39671a651a6218621a940914061a5a67575a390a3a2738273217376a2a0515031a62132a061a59873a2732173a653635282a15371))).map Grid.toRows)
private def box27686_8_gram328_run32 : Option (Grid 12) := box27686_8_gram328_run32Rows.map Grid.ofRows
private theorem box27686_8_gram328_run32_eq : (box27686_8_gram328_run0.bind (run row27686Orientation.signs 32 0x64939673769264926472637297627691967196b861a592a376929671a6514231a621862192a042a032a0a940914086b996b861a592a390a39671a651a6218621a940914061a5a67575a390a3a2738273217376a2a0515031a62132a061a59873a2732173a653635282a15371)) = box27686_8_gram328_run32 := by decide +kernel

private def box27686_8_gram328_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram328_run32.bind (run row27686Orientation.signs 22 0x64939673769264926472637297627691967196b861a592a376929671a6514231a621862192a042a032a0a940))).map Grid.toRows)
private def box27686_8_gram328_run64 : Option (Grid 12) := box27686_8_gram328_run64Rows.map Grid.ofRows
private theorem box27686_8_gram328_run64_eq : (box27686_8_gram328_run32.bind (run row27686Orientation.signs 22 0x64939673769264926472637297627691967196b861a592a376929671a6514231a621862192a042a032a0a940)) = box27686_8_gram328_run64 := by decide +kernel

private theorem box27686_8_gram328_run : box27686_8_gram326_right.bind (run row27686Orientation.signs 86 0x64939673769264926472637297627691967196b861a592a376929671a6514231a621862192a042a032a0a940914086b996b861a592a390a39671a651a6218621a940914061a5a67575a390a3a2738273217376a2a0515031a62132a061a59873a2732173a653635282a1537132a09740632090a397839873a27352732173605232a0a9409740a67587a375a3a983a2735273a0735371a3414031327097a3914375a1a471a371637143717031) = box27686_8_gram328_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x64939673769264926472637297627691967196b861a592a376929671a6514231a621862192a042a032a0a940914086b996b861a592a390a39671a651a6218621a940914061a5a67575a390a3a2738273217376a2a0515031a62132a061a59873a2732173a653635282a1537132a09740632090a397839873a27352732173605232a0a9409740a67587a375a3a983a2735273a0735371a3414031327097a3914375a1a471a371637143717031 box27686_8_gram328_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x64939673769264926472637297627691967196b861a592a376929671a6514231a621862192a042a032a0a940914086b996b861a592a390a39671a651a6218621a940914061a5a67575a390a3a2738273217376a2a0515031a62132a061a59873a2732173a653635282a15371 box27686_8_gram328_run32_eq (box27686_8_gram328_run64_eq))

def box27686_8_gram328 : Tree 12 := .close 86 0x64939673769264926472637297627691967196b861a592a376929671a6514231a621862192a042a032a0a940914086b996b861a592a390a39671a651a6218621a940914061a5a67575a390a3a2738273217376a2a0515031a62132a061a59873a2732173a653635282a1537132a09740632090a397839873a27352732173605232a0a9409740a67587a375a3a983a2735273a0735371a3414031327097a3914375a1a471a371637143717031
private theorem box27686_8_gram328_checked : box27686_8_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram326_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram328_run (by decide +kernel)

def box27686_8_gram326 : Tree 12 := .split 8 0x984084938073984087a3849380737031 1 7 (-99956054524324) box27686_8_gram327 box27686_8_gram328
private theorem box27686_8_gram326_checked : box27686_8_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram322_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram326_run box27686_8_gram326_left_eq box27686_8_gram326_right_eq box27686_8_gram327_checked box27686_8_gram328_checked

def box27686_8_gram322 : Tree 12 := .split 10 0x98a38471a940a03184a787a387a1a471a051a341 3 7 (613663746450) box27686_8_gram323 box27686_8_gram326
private theorem box27686_8_gram322_checked : box27686_8_gram322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram321_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram322_run box27686_8_gram322_left_eq box27686_8_gram322_right_eq box27686_8_gram323_checked box27686_8_gram326_checked

private def box27686_8_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram321_right.bind (run row27686Orientation.signs 2 0x71a3a341))).map Grid.toRows)
private def box27686_8_gram329_run0 : Option (Grid 12) := box27686_8_gram329_run0Rows.map Grid.ofRows
private theorem box27686_8_gram329_run0_eq : (box27686_8_gram321_right.bind (run row27686Orientation.signs 2 0x71a3a341)) = box27686_8_gram329_run0 := by decide +kernel

private theorem box27686_8_gram329_run : box27686_8_gram321_right.bind (run row27686Orientation.signs 2 0x71a3a341) = box27686_8_gram329_run0 :=
  box27686_8_gram329_run0_eq

def box27686_8_gram329 : Tree 12 := .close 2 0x71a3a341
private theorem box27686_8_gram329_checked : box27686_8_gram329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram321_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram329_run (by decide +kernel)

def box27686_8_gram321 : Tree 12 := .split 6 0x914092304031507343717031 1 10 (177576280376881) box27686_8_gram322 box27686_8_gram329
private theorem box27686_8_gram321_checked : box27686_8_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram320_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram321_run box27686_8_gram321_left_eq box27686_8_gram321_right_eq box27686_8_gram322_checked box27686_8_gram329_checked

private def box27686_8_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram320_right.bind (run row27686Orientation.signs 20 0x63206052a47132a0a273527332a075a350a3a273a173a073a031503132709230a371537143717031))).map Grid.toRows)
private def box27686_8_gram330_run0 : Option (Grid 12) := box27686_8_gram330_run0Rows.map Grid.ofRows
private theorem box27686_8_gram330_run0_eq : (box27686_8_gram320_right.bind (run row27686Orientation.signs 20 0x63206052a47132a0a273527332a075a350a3a273a173a073a031503132709230a371537143717031)) = box27686_8_gram330_run0 := by decide +kernel

private theorem box27686_8_gram330_run : box27686_8_gram320_right.bind (run row27686Orientation.signs 20 0x63206052a47132a0a273527332a075a350a3a273a173a073a031503132709230a371537143717031) = box27686_8_gram330_run0 :=
  box27686_8_gram330_run0_eq

private def box27686_8_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram330_run0 0 0 1 10 (171818689754010) false).map Grid.toRows)
private def box27686_8_gram330_left : Option (Grid 12) := box27686_8_gram330_leftRows.map Grid.ofRows
private theorem box27686_8_gram330_left_eq : splitChild? row27686Orientation.signs box27686_8_gram330_run0 0 0 1 10 (171818689754010) false = box27686_8_gram330_left := by decide +kernel

private def box27686_8_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram330_run0 0 0 1 10 (171818689754010) true).map Grid.toRows)
private def box27686_8_gram330_right : Option (Grid 12) := box27686_8_gram330_rightRows.map Grid.ofRows
private theorem box27686_8_gram330_right_eq : splitChild? row27686Orientation.signs box27686_8_gram330_run0 0 0 1 10 (171818689754010) true = box27686_8_gram330_right := by decide +kernel

private def box27686_8_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram330_left.bind (run row27686Orientation.signs 32 0x32a0a940984061a5a273a051a62132a0213061a590a350a38493a273a62132a0a9409840213061a5a2732173a65363528471a051a03132a080a350a3a2735273a051a341a03132a084a7a67587a375a350a3a27387a1a471a341a031))).map Grid.toRows)
private def box27686_8_gram331_run0 : Option (Grid 12) := box27686_8_gram331_run0Rows.map Grid.ofRows
private theorem box27686_8_gram331_run0_eq : (box27686_8_gram330_left.bind (run row27686Orientation.signs 32 0x32a0a940984061a5a273a051a62132a0213061a590a350a38493a273a62132a0a9409840213061a5a2732173a65363528471a051a03132a080a350a3a2735273a051a341a03132a084a7a67587a375a350a3a27387a1a471a341a031)) = box27686_8_gram331_run0 := by decide +kernel

private def box27686_8_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram331_run0.bind (run row27686Orientation.signs 14 0x32a0a940984061a5a273a051a62132a0213061a590a350a38493a273))).map Grid.toRows)
private def box27686_8_gram331_run32 : Option (Grid 12) := box27686_8_gram331_run32Rows.map Grid.ofRows
private theorem box27686_8_gram331_run32_eq : (box27686_8_gram331_run0.bind (run row27686Orientation.signs 14 0x32a0a940984061a5a273a051a62132a0213061a590a350a38493a273)) = box27686_8_gram331_run32 := by decide +kernel

private theorem box27686_8_gram331_run : box27686_8_gram330_left.bind (run row27686Orientation.signs 46 0x32a0a940984061a5a273a051a62132a0213061a590a350a38493a273a62132a0a9409840213061a5a2732173a65363528471a051a03132a080a350a3a2735273a051a341a03132a084a7a67587a375a350a3a27387a1a471a341a031) = box27686_8_gram331_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x32a0a940984061a5a273a051a62132a0213061a590a350a38493a273a62132a0a9409840213061a5a2732173a65363528471a051a03132a080a350a3a2735273a051a341a03132a084a7a67587a375a350a3a27387a1a471a341a031 box27686_8_gram331_run0_eq (box27686_8_gram331_run32_eq)

private def box27686_8_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram331_run32 0 0 3 7 (613663746450) false).map Grid.toRows)
private def box27686_8_gram331_left : Option (Grid 12) := box27686_8_gram331_leftRows.map Grid.ofRows
private theorem box27686_8_gram331_left_eq : splitChild? row27686Orientation.signs box27686_8_gram331_run32 0 0 3 7 (613663746450) false = box27686_8_gram331_left := by decide +kernel

private def box27686_8_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram331_run32 0 0 3 7 (613663746450) true).map Grid.toRows)
private def box27686_8_gram331_right : Option (Grid 12) := box27686_8_gram331_rightRows.map Grid.ofRows
private theorem box27686_8_gram331_right_eq : splitChild? row27686Orientation.signs box27686_8_gram331_run32 0 0 3 7 (613663746450) true = box27686_8_gram331_right := by decide +kernel

private def box27686_8_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram331_left.bind (run row27686Orientation.signs 32 0x97545493975395629652547192a0a9409540961096b895b675a392a371a390a350a3b573a273527360525471a341a03150314031862132a0a94098402130961061a5a675b79497a375a390a380a38493a2738273527381732173a073807391436052763282a1a471847153714371a341a031703150314031a621632132a0a94098402130321061a587a375a371a390a38493b783a27352732173a0738073a371537143717031a6212130))).map Grid.toRows)
private def box27686_8_gram332_run0 : Option (Grid 12) := box27686_8_gram332_run0Rows.map Grid.ofRows
private theorem box27686_8_gram332_run0_eq : (box27686_8_gram331_left.bind (run row27686Orientation.signs 32 0x97545493975395629652547192a0a9409540961096b895b675a392a371a390a350a3b573a273527360525471a341a03150314031862132a0a94098402130961061a5a675b79497a375a390a380a38493a2738273527381732173a073807391436052763282a1a471847153714371a341a031703150314031a621632132a0a94098402130321061a587a375a371a390a38493b783a27352732173a0738073a371537143717031a6212130)) = box27686_8_gram332_run0 := by decide +kernel

private def box27686_8_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram332_run0.bind (run row27686Orientation.signs 32 0x97545493975395629652547192a0a9409540961096b895b675a392a371a390a350a3b573a273527360525471a341a03150314031862132a0a94098402130961061a5a675b79497a375a390a380a38493a2738273527381732173a073807391436052763282a1a4718471))).map Grid.toRows)
private def box27686_8_gram332_run32 : Option (Grid 12) := box27686_8_gram332_run32Rows.map Grid.ofRows
private theorem box27686_8_gram332_run32_eq : (box27686_8_gram332_run0.bind (run row27686Orientation.signs 32 0x97545493975395629652547192a0a9409540961096b895b675a392a371a390a350a3b573a273527360525471a341a03150314031862132a0a94098402130961061a5a675b79497a375a390a380a38493a2738273527381732173a073807391436052763282a1a4718471)) = box27686_8_gram332_run32 := by decide +kernel

private def box27686_8_gram332_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram332_run32.bind (run row27686Orientation.signs 21 0x97545493975395629652547192a0a9409540961096b895b675a392a371a390a350a3b573a27352736052))).map Grid.toRows)
private def box27686_8_gram332_run64 : Option (Grid 12) := box27686_8_gram332_run64Rows.map Grid.ofRows
private theorem box27686_8_gram332_run64_eq : (box27686_8_gram332_run32.bind (run row27686Orientation.signs 21 0x97545493975395629652547192a0a9409540961096b895b675a392a371a390a350a3b573a27352736052)) = box27686_8_gram332_run64 := by decide +kernel

private theorem box27686_8_gram332_run : box27686_8_gram331_left.bind (run row27686Orientation.signs 85 0x97545493975395629652547192a0a9409540961096b895b675a392a371a390a350a3b573a273527360525471a341a03150314031862132a0a94098402130961061a5a675b79497a375a390a380a38493a2738273527381732173a073807391436052763282a1a471847153714371a341a031703150314031a621632132a0a94098402130321061a587a375a371a390a38493b783a27352732173a0738073a371537143717031a6212130) = box27686_8_gram332_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x97545493975395629652547192a0a9409540961096b895b675a392a371a390a350a3b573a273527360525471a341a03150314031862132a0a94098402130961061a5a675b79497a375a390a380a38493a2738273527381732173a073807391436052763282a1a471847153714371a341a031703150314031a621632132a0a94098402130321061a587a375a371a390a38493b783a27352732173a0738073a371537143717031a6212130 box27686_8_gram332_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x97545493975395629652547192a0a9409540961096b895b675a392a371a390a350a3b573a273527360525471a341a03150314031862132a0a94098402130961061a5a675b79497a375a390a380a38493a2738273527381732173a073807391436052763282a1a4718471 box27686_8_gram332_run32_eq (box27686_8_gram332_run64_eq))

def box27686_8_gram332 : Tree 12 := .close 85 0x97545493975395629652547192a0a9409540961096b895b675a392a371a390a350a3b573a273527360525471a341a03150314031862132a0a94098402130961061a5a675b79497a375a390a380a38493a2738273527381732173a073807391436052763282a1a471847153714371a341a031703150314031a621632132a0a94098402130321061a587a375a371a390a38493b783a27352732173a0738073a371537143717031a6212130
private theorem box27686_8_gram332_checked : box27686_8_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram331_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram332_run (by decide +kernel)

private def box27686_8_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram331_right.bind (run row27686Orientation.signs 32 0x9863637276917681637198619741916086b960a996b898b661a597539562a651862196a092a0a690a9409840213086b996b861a592a390a3a27382736052a651a341a621862196a032a0a9409840213061a590a380a38493a273827352732173a0739143605282a18471a651a0314031a62132a0a9409840213043a761a587a375a390a3a27352732173a651a3414031a62132a0a94043a761a575a390a3a2732173a07380737031a6212130))).map Grid.toRows)
private def box27686_8_gram333_run0 : Option (Grid 12) := box27686_8_gram333_run0Rows.map Grid.ofRows
private theorem box27686_8_gram333_run0_eq : (box27686_8_gram331_right.bind (run row27686Orientation.signs 32 0x9863637276917681637198619741916086b960a996b898b661a597539562a651862196a092a0a690a9409840213086b996b861a592a390a3a27382736052a651a341a621862196a032a0a9409840213061a590a380a38493a273827352732173a0739143605282a18471a651a0314031a62132a0a9409840213043a761a587a375a390a3a27352732173a651a3414031a62132a0a94043a761a575a390a3a2732173a07380737031a6212130)) = box27686_8_gram333_run0 := by decide +kernel

private def box27686_8_gram333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram333_run0.bind (run row27686Orientation.signs 32 0x9863637276917681637198619741916086b960a996b898b661a597539562a651862196a092a0a690a9409840213086b996b861a592a390a3a27382736052a651a341a621862196a032a0a9409840213061a590a380a38493a273827352732173a0739143605282a18471a651))).map Grid.toRows)
private def box27686_8_gram333_run32 : Option (Grid 12) := box27686_8_gram333_run32Rows.map Grid.ofRows
private theorem box27686_8_gram333_run32_eq : (box27686_8_gram333_run0.bind (run row27686Orientation.signs 32 0x9863637276917681637198619741916086b960a996b898b661a597539562a651862196a092a0a690a9409840213086b996b861a592a390a3a27382736052a651a341a621862196a032a0a9409840213061a590a380a38493a273827352732173a0739143605282a18471a651)) = box27686_8_gram333_run32 := by decide +kernel

private def box27686_8_gram333_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram333_run32.bind (run row27686Orientation.signs 22 0x9863637276917681637198619741916086b960a996b898b661a597539562a651862196a092a0a690a9409840))).map Grid.toRows)
private def box27686_8_gram333_run64 : Option (Grid 12) := box27686_8_gram333_run64Rows.map Grid.ofRows
private theorem box27686_8_gram333_run64_eq : (box27686_8_gram333_run32.bind (run row27686Orientation.signs 22 0x9863637276917681637198619741916086b960a996b898b661a597539562a651862196a092a0a690a9409840)) = box27686_8_gram333_run64 := by decide +kernel

private theorem box27686_8_gram333_run : box27686_8_gram331_right.bind (run row27686Orientation.signs 86 0x9863637276917681637198619741916086b960a996b898b661a597539562a651862196a092a0a690a9409840213086b996b861a592a390a3a27382736052a651a341a621862196a032a0a9409840213061a590a380a38493a273827352732173a0739143605282a18471a651a0314031a62132a0a9409840213043a761a587a375a390a3a27352732173a651a3414031a62132a0a94043a761a575a390a3a2732173a07380737031a6212130) = box27686_8_gram333_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x9863637276917681637198619741916086b960a996b898b661a597539562a651862196a092a0a690a9409840213086b996b861a592a390a3a27382736052a651a341a621862196a032a0a9409840213061a590a380a38493a273827352732173a0739143605282a18471a651a0314031a62132a0a9409840213043a761a587a375a390a3a27352732173a651a3414031a62132a0a94043a761a575a390a3a2732173a07380737031a6212130 box27686_8_gram333_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x9863637276917681637198619741916086b960a996b898b661a597539562a651862196a092a0a690a9409840213086b996b861a592a390a3a27382736052a651a341a621862196a032a0a9409840213061a590a380a38493a273827352732173a0739143605282a18471a651 box27686_8_gram333_run32_eq (box27686_8_gram333_run64_eq))

def box27686_8_gram333 : Tree 12 := .close 86 0x9863637276917681637198619741916086b960a996b898b661a597539562a651862196a092a0a690a9409840213086b996b861a592a390a3a27382736052a651a341a621862196a032a0a9409840213061a590a380a38493a273827352732173a0739143605282a18471a651a0314031a62132a0a9409840213043a761a587a375a390a3a27352732173a651a3414031a62132a0a94043a761a575a390a3a2732173a07380737031a6212130
private theorem box27686_8_gram333_checked : box27686_8_gram333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram331_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram333_run (by decide +kernel)

def box27686_8_gram331 : Tree 12 := .split 46 0x32a0a940984061a5a273a051a62132a0213061a590a350a38493a273a62132a0a9409840213061a5a2732173a65363528471a051a03132a080a350a3a2735273a051a341a03132a084a7a67587a375a350a3a27387a1a471a341a031 3 7 (613663746450) box27686_8_gram332 box27686_8_gram333
private theorem box27686_8_gram331_checked : box27686_8_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram330_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram331_run box27686_8_gram331_left_eq box27686_8_gram331_right_eq box27686_8_gram332_checked box27686_8_gram333_checked

private def box27686_8_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram330_right.bind (run row27686Orientation.signs 1 0x71a3))).map Grid.toRows)
private def box27686_8_gram334_run0 : Option (Grid 12) := box27686_8_gram334_run0Rows.map Grid.ofRows
private theorem box27686_8_gram334_run0_eq : (box27686_8_gram330_right.bind (run row27686Orientation.signs 1 0x71a3)) = box27686_8_gram334_run0 := by decide +kernel

private theorem box27686_8_gram334_run : box27686_8_gram330_right.bind (run row27686Orientation.signs 1 0x71a3) = box27686_8_gram334_run0 :=
  box27686_8_gram334_run0_eq

def box27686_8_gram334 : Tree 12 := .close 1 0x71a3
private theorem box27686_8_gram334_checked : box27686_8_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram330_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram334_run (by decide +kernel)

def box27686_8_gram330 : Tree 12 := .split 20 0x63206052a47132a0a273527332a075a350a3a273a173a073a031503132709230a371537143717031 1 10 (171818689754010) box27686_8_gram331 box27686_8_gram334
private theorem box27686_8_gram330_checked : box27686_8_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram320_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram330_run box27686_8_gram330_left_eq box27686_8_gram330_right_eq box27686_8_gram331_checked box27686_8_gram334_checked

def box27686_8_gram320 : Tree 12 := .split 3 0x9541a93175a3 1 7 (-88234466724836) box27686_8_gram321 box27686_8_gram330
private theorem box27686_8_gram320_checked : box27686_8_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram312_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram320_run box27686_8_gram320_left_eq box27686_8_gram320_right_eq box27686_8_gram321_checked box27686_8_gram330_checked

def box27686_8_gram312 : Tree 12 := .split 5 0x437575a354a1a471a351 3 7 (-11435552781389) box27686_8_gram313 box27686_8_gram320
theorem box27686_8_gram312_checked : box27686_8_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram242_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram312_run box27686_8_gram312_left_eq box27686_8_gram312_right_eq box27686_8_gram313_checked box27686_8_gram320_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
