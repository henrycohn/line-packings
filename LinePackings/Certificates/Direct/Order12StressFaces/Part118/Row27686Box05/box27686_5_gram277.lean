module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram276_left.bind (run row27686Orientation.signs 16 0xa0313270a17391437032a3714371703132709230213075a371a37032a3717031))).map Grid.toRows)
private def box27686_5_gram277_run0 : Option (Grid 12) := box27686_5_gram277_run0Rows.map Grid.ofRows
private theorem box27686_5_gram277_run0_eq : (box27686_5_gram276_left.bind (run row27686Orientation.signs 16 0xa0313270a17391437032a3714371703132709230213075a371a37032a3717031)) = box27686_5_gram277_run0 := by decide +kernel

private theorem box27686_5_gram277_run : box27686_5_gram276_left.bind (run row27686Orientation.signs 16 0xa0313270a17391437032a3714371703132709230213075a371a37032a3717031) = box27686_5_gram277_run0 :=
  box27686_5_gram277_run0_eq

private def box27686_5_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram277_run0 0 0 1 7 (-90711931647992) false).map Grid.toRows)
private def box27686_5_gram277_left : Option (Grid 12) := box27686_5_gram277_leftRows.map Grid.ofRows
private theorem box27686_5_gram277_left_eq : splitChild? row27686Orientation.signs box27686_5_gram277_run0 0 0 1 7 (-90711931647992) false = box27686_5_gram277_left := by decide +kernel

private def box27686_5_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram277_run0 0 0 1 7 (-90711931647992) true).map Grid.toRows)
private def box27686_5_gram277_right : Option (Grid 12) := box27686_5_gram277_rightRows.map Grid.ofRows
private theorem box27686_5_gram277_right_eq : splitChild? row27686Orientation.signs box27686_5_gram277_run0 0 0 1 7 (-90711931647992) true = box27686_5_gram277_right := by decide +kernel

private def box27686_5_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram277_left.bind (run row27686Orientation.signs 21 0xb398849398739840974080a384938091987184718431a0317031403187a3a173a3715371437197417341))).map Grid.toRows)
private def box27686_5_gram278_run0 : Option (Grid 12) := box27686_5_gram278_run0Rows.map Grid.ofRows
private theorem box27686_5_gram278_run0_eq : (box27686_5_gram277_left.bind (run row27686Orientation.signs 21 0xb398849398739840974080a384938091987184718431a0317031403187a3a173a3715371437197417341)) = box27686_5_gram278_run0 := by decide +kernel

private theorem box27686_5_gram278_run : box27686_5_gram277_left.bind (run row27686Orientation.signs 21 0xb398849398739840974080a384938091987184718431a0317031403187a3a173a3715371437197417341) = box27686_5_gram278_run0 :=
  box27686_5_gram278_run0_eq

private def box27686_5_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram278_run0 0 0 1 10 (173661523091275) false).map Grid.toRows)
private def box27686_5_gram278_left : Option (Grid 12) := box27686_5_gram278_leftRows.map Grid.ofRows
private theorem box27686_5_gram278_left_eq : splitChild? row27686Orientation.signs box27686_5_gram278_run0 0 0 1 10 (173661523091275) false = box27686_5_gram278_left := by decide +kernel

private def box27686_5_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram278_run0 0 0 1 10 (173661523091275) true).map Grid.toRows)
private def box27686_5_gram278_right : Option (Grid 12) := box27686_5_gram278_rightRows.map Grid.ofRows
private theorem box27686_5_gram278_right_eq : splitChild? row27686Orientation.signs box27686_5_gram278_run0 0 0 1 10 (173661523091275) true = box27686_5_gram278_right := by decide +kernel

private def box27686_5_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram278_left.bind (run row27686Orientation.signs 1 0x9140))).map Grid.toRows)
private def box27686_5_gram279_run0 : Option (Grid 12) := box27686_5_gram279_run0Rows.map Grid.ofRows
private theorem box27686_5_gram279_run0_eq : (box27686_5_gram278_left.bind (run row27686Orientation.signs 1 0x9140)) = box27686_5_gram279_run0 := by decide +kernel

private theorem box27686_5_gram279_run : box27686_5_gram278_left.bind (run row27686Orientation.signs 1 0x9140) = box27686_5_gram279_run0 :=
  box27686_5_gram279_run0_eq

private def box27686_5_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram279_run0 0 0 1 7 (-100652677313311) false).map Grid.toRows)
private def box27686_5_gram279_left : Option (Grid 12) := box27686_5_gram279_leftRows.map Grid.ofRows
private theorem box27686_5_gram279_left_eq : splitChild? row27686Orientation.signs box27686_5_gram279_run0 0 0 1 7 (-100652677313311) false = box27686_5_gram279_left := by decide +kernel

private def box27686_5_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram279_run0 0 0 1 7 (-100652677313311) true).map Grid.toRows)
private def box27686_5_gram279_right : Option (Grid 12) := box27686_5_gram279_rightRows.map Grid.ofRows
private theorem box27686_5_gram279_right_eq : splitChild? row27686Orientation.signs box27686_5_gram279_run0 0 0 1 7 (-100652677313311) true = box27686_5_gram279_right := by decide +kernel

private def box27686_5_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram279_left.bind (run row27686Orientation.signs 32 0xba73b753b562b352b732b5323270b7a8b39852b6b26575a3b2a38793ba83b7839873b573a27352735371703132709740b398b79487a375a3b78397839873a3715371874173417031))).map Grid.toRows)
private def box27686_5_gram280_run0 : Option (Grid 12) := box27686_5_gram280_run0Rows.map Grid.ofRows
private theorem box27686_5_gram280_run0_eq : (box27686_5_gram279_left.bind (run row27686Orientation.signs 32 0xba73b753b562b352b732b5323270b7a8b39852b6b26575a3b2a38793ba83b7839873b573a27352735371703132709740b398b79487a375a3b78397839873a3715371874173417031)) = box27686_5_gram280_run0 := by decide +kernel

private def box27686_5_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram280_run0.bind (run row27686Orientation.signs 4 0xba73b753b562b352))).map Grid.toRows)
private def box27686_5_gram280_run32 : Option (Grid 12) := box27686_5_gram280_run32Rows.map Grid.ofRows
private theorem box27686_5_gram280_run32_eq : (box27686_5_gram280_run0.bind (run row27686Orientation.signs 4 0xba73b753b562b352)) = box27686_5_gram280_run32 := by decide +kernel

private theorem box27686_5_gram280_run : box27686_5_gram279_left.bind (run row27686Orientation.signs 36 0xba73b753b562b352b732b5323270b7a8b39852b6b26575a3b2a38793ba83b7839873b573a27352735371703132709740b398b79487a375a3b78397839873a3715371874173417031) = box27686_5_gram280_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xba73b753b562b352b732b5323270b7a8b39852b6b26575a3b2a38793ba83b7839873b573a27352735371703132709740b398b79487a375a3b78397839873a3715371874173417031 box27686_5_gram280_run0_eq (box27686_5_gram280_run32_eq)

def box27686_5_gram280 : Tree 12 := .close 36 0xba73b753b562b352b732b5323270b7a8b39852b6b26575a3b2a38793ba83b7839873b573a27352735371703132709740b398b79487a375a3b78397839873a3715371874173417031
private theorem box27686_5_gram280_checked : box27686_5_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram279_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram280_run (by decide +kernel)

private def box27686_5_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram279_right.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a27352733270b398b79475a3b7839873a37153718741734197317031))).map Grid.toRows)
private def box27686_5_gram281_run0 : Option (Grid 12) := box27686_5_gram281_run0Rows.map Grid.ofRows
private theorem box27686_5_gram281_run0_eq : (box27686_5_gram279_right.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a27352733270b398b79475a3b7839873a37153718741734197317031)) = box27686_5_gram281_run0 := by decide +kernel

private theorem box27686_5_gram281_run : box27686_5_gram279_right.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a27352733270b398b79475a3b7839873a37153718741734197317031) = box27686_5_gram281_run0 :=
  box27686_5_gram281_run0_eq

def box27686_5_gram281 : Tree 12 := .close 17 0x52b6b2a3b573a27352733270b398b79475a3b7839873a37153718741734197317031
private theorem box27686_5_gram281_checked : box27686_5_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram279_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram281_run (by decide +kernel)

def box27686_5_gram279 : Tree 12 := .split 1 0x9140 1 7 (-100652677313311) box27686_5_gram280 box27686_5_gram281
private theorem box27686_5_gram279_checked : box27686_5_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram278_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram279_run box27686_5_gram279_left_eq box27686_5_gram279_right_eq box27686_5_gram280_checked box27686_5_gram281_checked

private def box27686_5_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram278_right.bind (run row27686Orientation.signs 22 0x85b4b584b493849385738471547153714371b39881a7b375b79487a375a371a3b7839783987387a173a1a371))).map Grid.toRows)
private def box27686_5_gram282_run0 : Option (Grid 12) := box27686_5_gram282_run0Rows.map Grid.ofRows
private theorem box27686_5_gram282_run0_eq : (box27686_5_gram278_right.bind (run row27686Orientation.signs 22 0x85b4b584b493849385738471547153714371b39881a7b375b79487a375a371a3b7839783987387a173a1a371)) = box27686_5_gram282_run0 := by decide +kernel

private theorem box27686_5_gram282_run : box27686_5_gram278_right.bind (run row27686Orientation.signs 22 0x85b4b584b493849385738471547153714371b39881a7b375b79487a375a371a3b7839783987387a173a1a371) = box27686_5_gram282_run0 :=
  box27686_5_gram282_run0_eq

def box27686_5_gram282 : Tree 12 := .close 22 0x85b4b584b493849385738471547153714371b39881a7b375b79487a375a371a3b7839783987387a173a1a371
private theorem box27686_5_gram282_checked : box27686_5_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram278_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram282_run (by decide +kernel)

def box27686_5_gram278 : Tree 12 := .split 21 0xb398849398739840974080a384938091987184718431a0317031403187a3a173a3715371437197417341 1 10 (173661523091275) box27686_5_gram279 box27686_5_gram282
private theorem box27686_5_gram278_checked : box27686_5_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram277_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram278_run box27686_5_gram278_left_eq box27686_5_gram278_right_eq box27686_5_gram279_checked box27686_5_gram282_checked

private def box27686_5_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram277_right.bind (run row27686Orientation.signs 32 0x8621619086b960a996b898b696a561a5a675a693a9739873957382739173217363729562635260527632967197318621a690974091402130321086b961a592a3a9739873a2738273527391732173a653769263526052703296a092a0a9409840974021306320321092a390a38493a273527321736052703282a19741973132a0a940984091402130321090a380a350a38493a27352732173a073a4718471a931a03170315031403132a0843021303210a67587a375a380a3a983a273a1732173a0739143a3715371437173417031))).map Grid.toRows)
private def box27686_5_gram283_run0 : Option (Grid 12) := box27686_5_gram283_run0Rows.map Grid.ofRows
private theorem box27686_5_gram283_run0_eq : (box27686_5_gram277_right.bind (run row27686Orientation.signs 32 0x8621619086b960a996b898b696a561a5a675a693a9739873957382739173217363729562635260527632967197318621a690974091402130321086b961a592a3a9739873a2738273527391732173a653769263526052703296a092a0a9409840974021306320321092a390a38493a273527321736052703282a19741973132a0a940984091402130321090a380a350a38493a27352732173a073a4718471a931a03170315031403132a0843021303210a67587a375a380a3a983a273a1732173a0739143a3715371437173417031)) = box27686_5_gram283_run0 := by decide +kernel

private def box27686_5_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram283_run0.bind (run row27686Orientation.signs 32 0x8621619086b960a996b898b696a561a5a675a693a9739873957382739173217363729562635260527632967197318621a690974091402130321086b961a592a3a9739873a2738273527391732173a653769263526052703296a092a0a9409840974021306320321092a390a38493a273527321736052703282a19741973132a0a940984091402130321090a380a3))).map Grid.toRows)
private def box27686_5_gram283_run32 : Option (Grid 12) := box27686_5_gram283_run32Rows.map Grid.ofRows
private theorem box27686_5_gram283_run32_eq : (box27686_5_gram283_run0.bind (run row27686Orientation.signs 32 0x8621619086b960a996b898b696a561a5a675a693a9739873957382739173217363729562635260527632967197318621a690974091402130321086b961a592a3a9739873a2738273527391732173a653769263526052703296a092a0a9409840974021306320321092a390a38493a273527321736052703282a19741973132a0a940984091402130321090a380a3)) = box27686_5_gram283_run32 := by decide +kernel

private def box27686_5_gram283_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram283_run32.bind (run row27686Orientation.signs 32 0x8621619086b960a996b898b696a561a5a675a693a9739873957382739173217363729562635260527632967197318621a690974091402130321086b961a592a3a9739873a2738273527391732173))).map Grid.toRows)
private def box27686_5_gram283_run64 : Option (Grid 12) := box27686_5_gram283_run64Rows.map Grid.ofRows
private theorem box27686_5_gram283_run64_eq : (box27686_5_gram283_run32.bind (run row27686Orientation.signs 32 0x8621619086b960a996b898b696a561a5a675a693a9739873957382739173217363729562635260527632967197318621a690974091402130321086b961a592a3a9739873a2738273527391732173)) = box27686_5_gram283_run64 := by decide +kernel

private def box27686_5_gram283_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram283_run64.bind (run row27686Orientation.signs 7 0x8621619086b960a996b898b696a5))).map Grid.toRows)
private def box27686_5_gram283_run96 : Option (Grid 12) := box27686_5_gram283_run96Rows.map Grid.ofRows
private theorem box27686_5_gram283_run96_eq : (box27686_5_gram283_run64.bind (run row27686Orientation.signs 7 0x8621619086b960a996b898b696a5)) = box27686_5_gram283_run96 := by decide +kernel

private theorem box27686_5_gram283_run : box27686_5_gram277_right.bind (run row27686Orientation.signs 103 0x8621619086b960a996b898b696a561a5a675a693a9739873957382739173217363729562635260527632967197318621a690974091402130321086b961a592a3a9739873a2738273527391732173a653769263526052703296a092a0a9409840974021306320321092a390a38493a273527321736052703282a19741973132a0a940984091402130321090a380a350a38493a27352732173a073a4718471a931a03170315031403132a0843021303210a67587a375a380a3a983a273a1732173a0739143a3715371437173417031) = box27686_5_gram283_run96 :=
  run_from_eq row27686Orientation.signs 32 71 0x8621619086b960a996b898b696a561a5a675a693a9739873957382739173217363729562635260527632967197318621a690974091402130321086b961a592a3a9739873a2738273527391732173a653769263526052703296a092a0a9409840974021306320321092a390a38493a273527321736052703282a19741973132a0a940984091402130321090a380a350a38493a27352732173a073a4718471a931a03170315031403132a0843021303210a67587a375a380a3a983a273a1732173a0739143a3715371437173417031 box27686_5_gram283_run0_eq (run_from_eq row27686Orientation.signs 32 39 0x8621619086b960a996b898b696a561a5a675a693a9739873957382739173217363729562635260527632967197318621a690974091402130321086b961a592a3a9739873a2738273527391732173a653769263526052703296a092a0a9409840974021306320321092a390a38493a273527321736052703282a19741973132a0a940984091402130321090a380a3 box27686_5_gram283_run32_eq (run_from_eq row27686Orientation.signs 32 7 0x8621619086b960a996b898b696a561a5a675a693a9739873957382739173217363729562635260527632967197318621a690974091402130321086b961a592a3a9739873a2738273527391732173 box27686_5_gram283_run64_eq (box27686_5_gram283_run96_eq)))

def box27686_5_gram283 : Tree 12 := .close 103 0x8621619086b960a996b898b696a561a5a675a693a9739873957382739173217363729562635260527632967197318621a690974091402130321086b961a592a3a9739873a2738273527391732173a653769263526052703296a092a0a9409840974021306320321092a390a38493a273527321736052703282a19741973132a0a940984091402130321090a380a350a38493a27352732173a073a4718471a931a03170315031403132a0843021303210a67587a375a380a3a983a273a1732173a0739143a3715371437173417031
private theorem box27686_5_gram283_checked : box27686_5_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram277_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram283_run (by decide +kernel)

def box27686_5_gram277 : Tree 12 := .split 16 0xa0313270a17391437032a3714371703132709230213075a371a37032a3717031 1 7 (-90711931647992) box27686_5_gram278 box27686_5_gram283
theorem box27686_5_gram277_checked : box27686_5_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram276_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram277_run box27686_5_gram277_left_eq box27686_5_gram277_right_eq box27686_5_gram278_checked box27686_5_gram283_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
