module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram2399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2381_right.bind (run row27686Orientation.signs 2 0x765361a5))).map Grid.toRows)
private def box27686_29_gram2399_run0 : Option (Grid 12) := box27686_29_gram2399_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2399_run0_eq : (box27686_29_gram2381_right.bind (run row27686Orientation.signs 2 0x765361a5)) = box27686_29_gram2399_run0 := by decide +kernel

private theorem box27686_29_gram2399_run : box27686_29_gram2381_right.bind (run row27686Orientation.signs 2 0x765361a5) = box27686_29_gram2399_run0 :=
  box27686_29_gram2399_run0_eq

private def box27686_29_gram2399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2399_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram2399_left : Option (Grid 12) := box27686_29_gram2399_leftRows.map Grid.ofRows
private theorem box27686_29_gram2399_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2399_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram2399_left := by decide +kernel

private def box27686_29_gram2399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2399_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram2399_right : Option (Grid 12) := box27686_29_gram2399_rightRows.map Grid.ofRows
private theorem box27686_29_gram2399_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2399_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram2399_right := by decide +kernel

private def box27686_29_gram2400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2399_left.bind (run row27686Orientation.signs 2 0x43a7a471))).map Grid.toRows)
private def box27686_29_gram2400_run0 : Option (Grid 12) := box27686_29_gram2400_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2400_run0_eq : (box27686_29_gram2399_left.bind (run row27686Orientation.signs 2 0x43a7a471)) = box27686_29_gram2400_run0 := by decide +kernel

private theorem box27686_29_gram2400_run : box27686_29_gram2399_left.bind (run row27686Orientation.signs 2 0x43a7a471) = box27686_29_gram2400_run0 :=
  box27686_29_gram2400_run0_eq

private def box27686_29_gram2400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2400_run0 0 0 3 7 (39001679325525) false).map Grid.toRows)
private def box27686_29_gram2400_left : Option (Grid 12) := box27686_29_gram2400_leftRows.map Grid.ofRows
private theorem box27686_29_gram2400_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2400_run0 0 0 3 7 (39001679325525) false = box27686_29_gram2400_left := by decide +kernel

private def box27686_29_gram2400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2400_run0 0 0 3 7 (39001679325525) true).map Grid.toRows)
private def box27686_29_gram2400_right : Option (Grid 12) := box27686_29_gram2400_rightRows.map Grid.ofRows
private theorem box27686_29_gram2400_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2400_run0 0 0 3 7 (39001679325525) true = box27686_29_gram2400_right := by decide +kernel

private def box27686_29_gram2401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2400_left.bind (run row27686Orientation.signs 2 0x43717031))).map Grid.toRows)
private def box27686_29_gram2401_run0 : Option (Grid 12) := box27686_29_gram2401_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2401_run0_eq : (box27686_29_gram2400_left.bind (run row27686Orientation.signs 2 0x43717031)) = box27686_29_gram2401_run0 := by decide +kernel

private theorem box27686_29_gram2401_run : box27686_29_gram2400_left.bind (run row27686Orientation.signs 2 0x43717031) = box27686_29_gram2401_run0 :=
  box27686_29_gram2401_run0_eq

private def box27686_29_gram2401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2401_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2401_left : Option (Grid 12) := box27686_29_gram2401_leftRows.map Grid.ofRows
private theorem box27686_29_gram2401_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2401_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2401_left := by decide +kernel

private def box27686_29_gram2401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2401_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2401_right : Option (Grid 12) := box27686_29_gram2401_rightRows.map Grid.ofRows
private theorem box27686_29_gram2401_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2401_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2401_right := by decide +kernel

private def box27686_29_gram2402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2401_left.bind (run row27686Orientation.signs 28 0xa94061a590a3817321733210217387a1a94032102173a0515031a6213210a27321735073904353714031321043a787a3217375a1a471a371))).map Grid.toRows)
private def box27686_29_gram2402_run0 : Option (Grid 12) := box27686_29_gram2402_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2402_run0_eq : (box27686_29_gram2401_left.bind (run row27686Orientation.signs 28 0xa94061a590a3817321733210217387a1a94032102173a0515031a6213210a27321735073904353714031321043a787a3217375a1a471a371)) = box27686_29_gram2402_run0 := by decide +kernel

private theorem box27686_29_gram2402_run : box27686_29_gram2401_left.bind (run row27686Orientation.signs 28 0xa94061a590a3817321733210217387a1a94032102173a0515031a6213210a27321735073904353714031321043a787a3217375a1a471a371) = box27686_29_gram2402_run0 :=
  box27686_29_gram2402_run0_eq

private def box27686_29_gram2402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2402_run0 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram2402_left : Option (Grid 12) := box27686_29_gram2402_leftRows.map Grid.ofRows
private theorem box27686_29_gram2402_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2402_run0 0 0 1 7 (-45873244227345) false = box27686_29_gram2402_left := by decide +kernel

private def box27686_29_gram2402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2402_run0 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram2402_right : Option (Grid 12) := box27686_29_gram2402_rightRows.map Grid.ofRows
private theorem box27686_29_gram2402_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2402_run0 0 0 1 7 (-45873244227345) true = box27686_29_gram2402_right := by decide +kernel

private def box27686_29_gram2403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2402_left.bind (run row27686Orientation.signs 19 0x96b898b698739671867197317621984084a7617587a380a3817321739143a471a37143717621))).map Grid.toRows)
private def box27686_29_gram2403_run0 : Option (Grid 12) := box27686_29_gram2403_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2403_run0_eq : (box27686_29_gram2402_left.bind (run row27686Orientation.signs 19 0x96b898b698739671867197317621984084a7617587a380a3817321739143a471a37143717621)) = box27686_29_gram2403_run0 := by decide +kernel

private theorem box27686_29_gram2403_run : box27686_29_gram2402_left.bind (run row27686Orientation.signs 19 0x96b898b698739671867197317621984084a7617587a380a3817321739143a471a37143717621) = box27686_29_gram2403_run0 :=
  box27686_29_gram2403_run0_eq

def box27686_29_gram2403 : Tree 12 := .close 19 0x96b898b698739671867197317621984084a7617587a380a3817321739143a471a37143717621
private theorem box27686_29_gram2403_checked : box27686_29_gram2403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2402_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2403_run (by decide +kernel)

private def box27686_29_gram2404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2402_right.bind (run row27686Orientation.signs 32 0x6490648086b996b884a798b690a380736072605287a19671867164719731503140317621a940984084a7617587a390a380a3527381732173a0738073914387a175a1a471a3715371437170317621))).map Grid.toRows)
private def box27686_29_gram2404_run0 : Option (Grid 12) := box27686_29_gram2404_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2404_run0_eq : (box27686_29_gram2402_right.bind (run row27686Orientation.signs 32 0x6490648086b996b884a798b690a380736072605287a19671867164719731503140317621a940984084a7617587a390a380a3527381732173a0738073914387a175a1a471a3715371437170317621)) = box27686_29_gram2404_run0 := by decide +kernel

private def box27686_29_gram2404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2404_run0.bind (run row27686Orientation.signs 7 0x6490648086b996b884a798b690a3))).map Grid.toRows)
private def box27686_29_gram2404_run32 : Option (Grid 12) := box27686_29_gram2404_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2404_run32_eq : (box27686_29_gram2404_run0.bind (run row27686Orientation.signs 7 0x6490648086b996b884a798b690a3)) = box27686_29_gram2404_run32 := by decide +kernel

private theorem box27686_29_gram2404_run : box27686_29_gram2402_right.bind (run row27686Orientation.signs 39 0x6490648086b996b884a798b690a380736072605287a19671867164719731503140317621a940984084a7617587a390a380a3527381732173a0738073914387a175a1a471a3715371437170317621) = box27686_29_gram2404_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x6490648086b996b884a798b690a380736072605287a19671867164719731503140317621a940984084a7617587a390a380a3527381732173a0738073914387a175a1a471a3715371437170317621 box27686_29_gram2404_run0_eq (box27686_29_gram2404_run32_eq)

def box27686_29_gram2404 : Tree 12 := .close 39 0x6490648086b996b884a798b690a380736072605287a19671867164719731503140317621a940984084a7617587a390a380a3527381732173a0738073914387a175a1a471a3715371437170317621
private theorem box27686_29_gram2404_checked : box27686_29_gram2404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2402_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2404_run (by decide +kernel)

def box27686_29_gram2402 : Tree 12 := .split 28 0xa94061a590a3817321733210217387a1a94032102173a0515031a6213210a27321735073904353714031321043a787a3217375a1a471a371 1 7 (-45873244227345) box27686_29_gram2403 box27686_29_gram2404
private theorem box27686_29_gram2402_checked : box27686_29_gram2402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2401_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2402_run box27686_29_gram2402_left_eq box27686_29_gram2402_right_eq box27686_29_gram2403_checked box27686_29_gram2404_checked

private def box27686_29_gram2405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2401_right.bind (run row27686Orientation.signs 24 0x82732173321061a5217387a1a6219140321061a58173217387a182a1321021734031a621321043a761a587a32173a371))).map Grid.toRows)
private def box27686_29_gram2405_run0 : Option (Grid 12) := box27686_29_gram2405_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2405_run0_eq : (box27686_29_gram2401_right.bind (run row27686Orientation.signs 24 0x82732173321061a5217387a1a6219140321061a58173217387a182a1321021734031a621321043a761a587a32173a371)) = box27686_29_gram2405_run0 := by decide +kernel

private theorem box27686_29_gram2405_run : box27686_29_gram2401_right.bind (run row27686Orientation.signs 24 0x82732173321061a5217387a1a6219140321061a58173217387a182a1321021734031a621321043a761a587a32173a371) = box27686_29_gram2405_run0 :=
  box27686_29_gram2405_run0_eq

private def box27686_29_gram2405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2405_run0 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram2405_left : Option (Grid 12) := box27686_29_gram2405_leftRows.map Grid.ofRows
private theorem box27686_29_gram2405_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2405_run0 0 0 1 7 (-45873244227345) false = box27686_29_gram2405_left := by decide +kernel

private def box27686_29_gram2405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2405_run0 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram2405_right : Option (Grid 12) := box27686_29_gram2405_rightRows.map Grid.ofRows
private theorem box27686_29_gram2405_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2405_run0 0 0 1 7 (-45873244227345) true = box27686_29_gram2405_right := by decide +kernel

private def box27686_29_gram2406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2405_left.bind (run row27686Orientation.signs 32 0x81b6b17661a5b175b765b794b193b573b792a6218621914086b9b39898b6b29661a592a390a3a273827381732173967197314031a6218621762132a0a940984084a76175b79487a3a27381732173a07380739143904375a1a471a37153714371973170317621))).map Grid.toRows)
private def box27686_29_gram2406_run0 : Option (Grid 12) := box27686_29_gram2406_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2406_run0_eq : (box27686_29_gram2405_left.bind (run row27686Orientation.signs 32 0x81b6b17661a5b175b765b794b193b573b792a6218621914086b9b39898b6b29661a592a390a3a273827381732173967197314031a6218621762132a0a940984084a76175b79487a3a27381732173a07380739143904375a1a471a37153714371973170317621)) = box27686_29_gram2406_run0 := by decide +kernel

private def box27686_29_gram2406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2406_run0.bind (run row27686Orientation.signs 19 0x81b6b17661a5b175b765b794b193b573b792a6218621914086b9b39898b6b29661a592a390a3))).map Grid.toRows)
private def box27686_29_gram2406_run32 : Option (Grid 12) := box27686_29_gram2406_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2406_run32_eq : (box27686_29_gram2406_run0.bind (run row27686Orientation.signs 19 0x81b6b17661a5b175b765b794b193b573b792a6218621914086b9b39898b6b29661a592a390a3)) = box27686_29_gram2406_run32 := by decide +kernel

private theorem box27686_29_gram2406_run : box27686_29_gram2405_left.bind (run row27686Orientation.signs 51 0x81b6b17661a5b175b765b794b193b573b792a6218621914086b9b39898b6b29661a592a390a3a273827381732173967197314031a6218621762132a0a940984084a76175b79487a3a27381732173a07380739143904375a1a471a37153714371973170317621) = box27686_29_gram2406_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x81b6b17661a5b175b765b794b193b573b792a6218621914086b9b39898b6b29661a592a390a3a273827381732173967197314031a6218621762132a0a940984084a76175b79487a3a27381732173a07380739143904375a1a471a37153714371973170317621 box27686_29_gram2406_run0_eq (box27686_29_gram2406_run32_eq)

def box27686_29_gram2406 : Tree 12 := .close 51 0x81b6b17661a5b175b765b794b193b573b792a6218621914086b9b39898b6b29661a592a390a3a273827381732173967197314031a6218621762132a0a940984084a76175b79487a3a27381732173a07380739143904375a1a471a37153714371973170317621
private theorem box27686_29_gram2406_checked : box27686_29_gram2406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2405_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2406_run (by decide +kernel)

private def box27686_29_gram2407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2405_right.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b17661a56175b794b19398a2b7929731a6218621762192a0a940914086b998b6b2966175b38492a390a3a27382738173217398539543b162967185715371973140318621762132a0a94084a76175957487a3a27381732173a073914387a175a154a1a471a3714371973170317621))).map Grid.toRows)
private def box27686_29_gram2407_run0 : Option (Grid 12) := box27686_29_gram2407_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2407_run0_eq : (box27686_29_gram2405_right.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b17661a56175b794b19398a2b7929731a6218621762192a0a940914086b998b6b2966175b38492a390a3a27382738173217398539543b162967185715371973140318621762132a0a94084a76175957487a3a27381732173a073914387a175a154a1a471a3714371973170317621)) = box27686_29_gram2407_run0 := by decide +kernel

private def box27686_29_gram2407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2407_run0.bind (run row27686Orientation.signs 27 0x61b8b19898b681b6b17661a56175b794b19398a2b7929731a6218621762192a0a940914086b998b6b2966175b38492a390a3a2738273))).map Grid.toRows)
private def box27686_29_gram2407_run32 : Option (Grid 12) := box27686_29_gram2407_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2407_run32_eq : (box27686_29_gram2407_run0.bind (run row27686Orientation.signs 27 0x61b8b19898b681b6b17661a56175b794b19398a2b7929731a6218621762192a0a940914086b998b6b2966175b38492a390a3a2738273)) = box27686_29_gram2407_run32 := by decide +kernel

private theorem box27686_29_gram2407_run : box27686_29_gram2405_right.bind (run row27686Orientation.signs 59 0x61b8b19898b681b6b17661a56175b794b19398a2b7929731a6218621762192a0a940914086b998b6b2966175b38492a390a3a27382738173217398539543b162967185715371973140318621762132a0a94084a76175957487a3a27381732173a073914387a175a154a1a471a3714371973170317621) = box27686_29_gram2407_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x61b8b19898b681b6b17661a56175b794b19398a2b7929731a6218621762192a0a940914086b998b6b2966175b38492a390a3a27382738173217398539543b162967185715371973140318621762132a0a94084a76175957487a3a27381732173a073914387a175a154a1a471a3714371973170317621 box27686_29_gram2407_run0_eq (box27686_29_gram2407_run32_eq)

def box27686_29_gram2407 : Tree 12 := .close 59 0x61b8b19898b681b6b17661a56175b794b19398a2b7929731a6218621762192a0a940914086b998b6b2966175b38492a390a3a27382738173217398539543b162967185715371973140318621762132a0a94084a76175957487a3a27381732173a073914387a175a154a1a471a3714371973170317621
private theorem box27686_29_gram2407_checked : box27686_29_gram2407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2405_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2407_run (by decide +kernel)

def box27686_29_gram2405 : Tree 12 := .split 24 0x82732173321061a5217387a1a6219140321061a58173217387a182a1321021734031a621321043a761a587a32173a371 1 7 (-45873244227345) box27686_29_gram2406 box27686_29_gram2407
private theorem box27686_29_gram2405_checked : box27686_29_gram2405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2401_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2405_run box27686_29_gram2405_left_eq box27686_29_gram2405_right_eq box27686_29_gram2406_checked box27686_29_gram2407_checked

def box27686_29_gram2401 : Tree 12 := .split 2 0x43717031 1 10 (136203488554297) box27686_29_gram2402 box27686_29_gram2405
private theorem box27686_29_gram2401_checked : box27686_29_gram2401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2400_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2401_run box27686_29_gram2401_left_eq box27686_29_gram2401_right_eq box27686_29_gram2402_checked box27686_29_gram2405_checked

private def box27686_29_gram2408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2400_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_29_gram2408_run0 : Option (Grid 12) := box27686_29_gram2408_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2408_run0_eq : (box27686_29_gram2400_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_29_gram2408_run0 := by decide +kernel

private theorem box27686_29_gram2408_run : box27686_29_gram2400_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_29_gram2408_run0 :=
  box27686_29_gram2408_run0_eq

private def box27686_29_gram2408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2408_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2408_left : Option (Grid 12) := box27686_29_gram2408_leftRows.map Grid.ofRows
private theorem box27686_29_gram2408_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2408_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2408_left := by decide +kernel

private def box27686_29_gram2408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2408_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2408_right : Option (Grid 12) := box27686_29_gram2408_rightRows.map Grid.ofRows
private theorem box27686_29_gram2408_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2408_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2408_right := by decide +kernel

private def box27686_29_gram2409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2408_left.bind (run row27686Orientation.signs 32 0x61a58573217387a1a62186219140321061a59574a2738273817321739731a621321061a5a2732173914387a182a153714031a621321043a787a3a273217375a154a1a371))).map Grid.toRows)
private def box27686_29_gram2409_run0 : Option (Grid 12) := box27686_29_gram2409_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2409_run0_eq : (box27686_29_gram2408_left.bind (run row27686Orientation.signs 32 0x61a58573217387a1a62186219140321061a59574a2738273817321739731a621321061a5a2732173914387a182a153714031a621321043a787a3a273217375a154a1a371)) = box27686_29_gram2409_run0 := by decide +kernel

private def box27686_29_gram2409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2409_run0.bind (run row27686Orientation.signs 2 0x61a58573))).map Grid.toRows)
private def box27686_29_gram2409_run32 : Option (Grid 12) := box27686_29_gram2409_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2409_run32_eq : (box27686_29_gram2409_run0.bind (run row27686Orientation.signs 2 0x61a58573)) = box27686_29_gram2409_run32 := by decide +kernel

private theorem box27686_29_gram2409_run : box27686_29_gram2408_left.bind (run row27686Orientation.signs 34 0x61a58573217387a1a62186219140321061a59574a2738273817321739731a621321061a5a2732173914387a182a153714031a621321043a787a3a273217375a154a1a371) = box27686_29_gram2409_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x61a58573217387a1a62186219140321061a59574a2738273817321739731a621321061a5a2732173914387a182a153714031a621321043a787a3a273217375a154a1a371 box27686_29_gram2409_run0_eq (box27686_29_gram2409_run32_eq)

private def box27686_29_gram2409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2409_run32 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram2409_left : Option (Grid 12) := box27686_29_gram2409_leftRows.map Grid.ofRows
private theorem box27686_29_gram2409_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2409_run32 0 0 1 7 (-45873244227345) false = box27686_29_gram2409_left := by decide +kernel

private def box27686_29_gram2409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2409_run32 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram2409_right : Option (Grid 12) := box27686_29_gram2409_rightRows.map Grid.ofRows
private theorem box27686_29_gram2409_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2409_run32 0 0 1 7 (-45873244227345) true = box27686_29_gram2409_right := by decide +kernel

private def box27686_29_gram2410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2409_left.bind (run row27686Orientation.signs 32 0x409898b69873807390439671847170519731403186217621984086b984a798b6617587a382a380a3a27381732173a073507398539543914375a19671a4715471a37153714371973170317621))).map Grid.toRows)
private def box27686_29_gram2410_run0 : Option (Grid 12) := box27686_29_gram2410_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2410_run0_eq : (box27686_29_gram2409_left.bind (run row27686Orientation.signs 32 0x409898b69873807390439671847170519731403186217621984086b984a798b6617587a382a380a3a27381732173a073507398539543914375a19671a4715471a37153714371973170317621)) = box27686_29_gram2410_run0 := by decide +kernel

private def box27686_29_gram2410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2410_run0.bind (run row27686Orientation.signs 6 0x409898b69873807390439671))).map Grid.toRows)
private def box27686_29_gram2410_run32 : Option (Grid 12) := box27686_29_gram2410_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2410_run32_eq : (box27686_29_gram2410_run0.bind (run row27686Orientation.signs 6 0x409898b69873807390439671)) = box27686_29_gram2410_run32 := by decide +kernel

private theorem box27686_29_gram2410_run : box27686_29_gram2409_left.bind (run row27686Orientation.signs 38 0x409898b69873807390439671847170519731403186217621984086b984a798b6617587a382a380a3a27381732173a073507398539543914375a19671a4715471a37153714371973170317621) = box27686_29_gram2410_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x409898b69873807390439671847170519731403186217621984086b984a798b6617587a382a380a3a27381732173a073507398539543914375a19671a4715471a37153714371973170317621 box27686_29_gram2410_run0_eq (box27686_29_gram2410_run32_eq)

def box27686_29_gram2410 : Tree 12 := .close 38 0x409898b69873807390439671847170519731403186217621984086b984a798b6617587a382a380a3a27381732173a073507398539543914375a19671a4715471a37153714371973170317621
private theorem box27686_29_gram2410_checked : box27686_29_gram2410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2409_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2410_run (by decide +kernel)

private def box27686_29_gram2411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2409_right.bind (run row27686Orientation.signs 26 0x96b898b69671973186217621984084a7617587a382a380a3a27381732173a07380739143904387a175a1a471a371437170317621))).map Grid.toRows)
private def box27686_29_gram2411_run0 : Option (Grid 12) := box27686_29_gram2411_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2411_run0_eq : (box27686_29_gram2409_right.bind (run row27686Orientation.signs 26 0x96b898b69671973186217621984084a7617587a382a380a3a27381732173a07380739143904387a175a1a471a371437170317621)) = box27686_29_gram2411_run0 := by decide +kernel

private theorem box27686_29_gram2411_run : box27686_29_gram2409_right.bind (run row27686Orientation.signs 26 0x96b898b69671973186217621984084a7617587a382a380a3a27381732173a07380739143904387a175a1a471a371437170317621) = box27686_29_gram2411_run0 :=
  box27686_29_gram2411_run0_eq

def box27686_29_gram2411 : Tree 12 := .close 26 0x96b898b69671973186217621984084a7617587a382a380a3a27381732173a07380739143904387a175a1a471a371437170317621
private theorem box27686_29_gram2411_checked : box27686_29_gram2411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2409_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2411_run (by decide +kernel)

def box27686_29_gram2409 : Tree 12 := .split 34 0x61a58573217387a1a62186219140321061a59574a2738273817321739731a621321061a5a2732173914387a182a153714031a621321043a787a3a273217375a154a1a371 1 7 (-45873244227345) box27686_29_gram2410 box27686_29_gram2411
private theorem box27686_29_gram2409_checked : box27686_29_gram2409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2408_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2409_run box27686_29_gram2409_left_eq box27686_29_gram2409_right_eq box27686_29_gram2410_checked box27686_29_gram2411_checked

private def box27686_29_gram2412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2408_right.bind (run row27686Orientation.signs 14 0x827321739140321061a5217387a14031a621321087a3a2732173a371))).map Grid.toRows)
private def box27686_29_gram2412_run0 : Option (Grid 12) := box27686_29_gram2412_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2412_run0_eq : (box27686_29_gram2408_right.bind (run row27686Orientation.signs 14 0x827321739140321061a5217387a14031a621321087a3a2732173a371)) = box27686_29_gram2412_run0 := by decide +kernel

private theorem box27686_29_gram2412_run : box27686_29_gram2408_right.bind (run row27686Orientation.signs 14 0x827321739140321061a5217387a14031a621321087a3a2732173a371) = box27686_29_gram2412_run0 :=
  box27686_29_gram2412_run0_eq

private def box27686_29_gram2412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2412_run0 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram2412_left : Option (Grid 12) := box27686_29_gram2412_leftRows.map Grid.ofRows
private theorem box27686_29_gram2412_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2412_run0 0 0 1 7 (-45873244227345) false = box27686_29_gram2412_left := by decide +kernel

private def box27686_29_gram2412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2412_run0 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram2412_right : Option (Grid 12) := box27686_29_gram2412_rightRows.map Grid.ofRows
private theorem box27686_29_gram2412_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2412_run0 0 0 1 7 (-45873244227345) true = box27686_29_gram2412_right := by decide +kernel

private def box27686_29_gram2413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2412_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6617582732173967186719731762132a0984084a7617587a380a3a27381732173a07380739143904375a1a471a371437170317621))).map Grid.toRows)
private def box27686_29_gram2413_run0 : Option (Grid 12) := box27686_29_gram2413_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2413_run0_eq : (box27686_29_gram2412_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6617582732173967186719731762132a0984084a7617587a380a3a27381732173a07380739143904375a1a471a371437170317621)) = box27686_29_gram2413_run0 := by decide +kernel

private theorem box27686_29_gram2413_run : box27686_29_gram2412_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6617582732173967186719731762132a0984084a7617587a380a3a27381732173a07380739143904375a1a471a371437170317621) = box27686_29_gram2413_run0 :=
  box27686_29_gram2413_run0_eq

def box27686_29_gram2413 : Tree 12 := .close 32 0x81628132826186b996b898b6617582732173967186719731762132a0984084a7617587a380a3a27381732173a07380739143904375a1a471a371437170317621
private theorem box27686_29_gram2413_checked : box27686_29_gram2413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2412_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2413_run (by decide +kernel)

private def box27686_29_gram2414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2412_right.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b1766175b19398a2b792b16296718621762192a0a94086b998b6b2966175b794b38492a390a3a2738273817321739853954382a1967154715371973140318621762132a0a94084a76175957487a38573a27381732173a0739143a07287a175a154a1a471a37153714371973170317621))).map Grid.toRows)
private def box27686_29_gram2414_run0 : Option (Grid 12) := box27686_29_gram2414_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2414_run0_eq : (box27686_29_gram2412_right.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b1766175b19398a2b792b16296718621762192a0a94086b998b6b2966175b794b38492a390a3a2738273817321739853954382a1967154715371973140318621762132a0a94084a76175957487a38573a27381732173a0739143a07287a175a154a1a471a37153714371973170317621)) = box27686_29_gram2414_run0 := by decide +kernel

private def box27686_29_gram2414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2414_run0.bind (run row27686Orientation.signs 28 0x61b8b19898b681b6b1766175b19398a2b792b16296718621762192a0a94086b998b6b2966175b794b38492a390a3a2738273817321739853))).map Grid.toRows)
private def box27686_29_gram2414_run32 : Option (Grid 12) := box27686_29_gram2414_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2414_run32_eq : (box27686_29_gram2414_run0.bind (run row27686Orientation.signs 28 0x61b8b19898b681b6b1766175b19398a2b792b16296718621762192a0a94086b998b6b2966175b794b38492a390a3a2738273817321739853)) = box27686_29_gram2414_run32 := by decide +kernel

private theorem box27686_29_gram2414_run : box27686_29_gram2412_right.bind (run row27686Orientation.signs 60 0x61b8b19898b681b6b1766175b19398a2b792b16296718621762192a0a94086b998b6b2966175b794b38492a390a3a2738273817321739853954382a1967154715371973140318621762132a0a94084a76175957487a38573a27381732173a0739143a07287a175a154a1a471a37153714371973170317621) = box27686_29_gram2414_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x61b8b19898b681b6b1766175b19398a2b792b16296718621762192a0a94086b998b6b2966175b794b38492a390a3a2738273817321739853954382a1967154715371973140318621762132a0a94084a76175957487a38573a27381732173a0739143a07287a175a154a1a471a37153714371973170317621 box27686_29_gram2414_run0_eq (box27686_29_gram2414_run32_eq)

def box27686_29_gram2414 : Tree 12 := .close 60 0x61b8b19898b681b6b1766175b19398a2b792b16296718621762192a0a94086b998b6b2966175b794b38492a390a3a2738273817321739853954382a1967154715371973140318621762132a0a94084a76175957487a38573a27381732173a0739143a07287a175a154a1a471a37153714371973170317621
private theorem box27686_29_gram2414_checked : box27686_29_gram2414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2412_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2414_run (by decide +kernel)

def box27686_29_gram2412 : Tree 12 := .split 14 0x827321739140321061a5217387a14031a621321087a3a2732173a371 1 7 (-45873244227345) box27686_29_gram2413 box27686_29_gram2414
private theorem box27686_29_gram2412_checked : box27686_29_gram2412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2408_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2412_run box27686_29_gram2412_left_eq box27686_29_gram2412_right_eq box27686_29_gram2413_checked box27686_29_gram2414_checked

def box27686_29_gram2408 : Tree 12 := .split 1 0x4371 1 10 (136203488554297) box27686_29_gram2409 box27686_29_gram2412
private theorem box27686_29_gram2408_checked : box27686_29_gram2408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2400_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2408_run box27686_29_gram2408_left_eq box27686_29_gram2408_right_eq box27686_29_gram2409_checked box27686_29_gram2412_checked

def box27686_29_gram2400 : Tree 12 := .split 2 0x43a7a471 3 7 (39001679325525) box27686_29_gram2401 box27686_29_gram2408
private theorem box27686_29_gram2400_checked : box27686_29_gram2400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2399_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2400_run box27686_29_gram2400_left_eq box27686_29_gram2400_right_eq box27686_29_gram2401_checked box27686_29_gram2408_checked

private def box27686_29_gram2415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2399_right.bind (run row27686Orientation.signs 13 0x64a16471a621617521734031762143a7617575a1a47143717621))).map Grid.toRows)
private def box27686_29_gram2415_run0 : Option (Grid 12) := box27686_29_gram2415_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2415_run0_eq : (box27686_29_gram2399_right.bind (run row27686Orientation.signs 13 0x64a16471a621617521734031762143a7617575a1a47143717621)) = box27686_29_gram2415_run0 := by decide +kernel

private theorem box27686_29_gram2415_run : box27686_29_gram2399_right.bind (run row27686Orientation.signs 13 0x64a16471a621617521734031762143a7617575a1a47143717621) = box27686_29_gram2415_run0 :=
  box27686_29_gram2415_run0_eq

private def box27686_29_gram2415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2415_run0 0 0 3 7 (39001679325525) false).map Grid.toRows)
private def box27686_29_gram2415_left : Option (Grid 12) := box27686_29_gram2415_leftRows.map Grid.ofRows
private theorem box27686_29_gram2415_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2415_run0 0 0 3 7 (39001679325525) false = box27686_29_gram2415_left := by decide +kernel

private def box27686_29_gram2415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2415_run0 0 0 3 7 (39001679325525) true).map Grid.toRows)
private def box27686_29_gram2415_right : Option (Grid 12) := box27686_29_gram2415_rightRows.map Grid.ofRows
private theorem box27686_29_gram2415_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2415_run0 0 0 3 7 (39001679325525) true = box27686_29_gram2415_right := by decide +kernel

private def box27686_29_gram2416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2415_left.bind (run row27686Orientation.signs 32 0x61752130321061a5b193a273827321734231a621762191402130321061a56175b38490a38173217350735031a62176212130321084a761a561752173703287a1a6217621a94021303210617575a390a381732173a0739143703287a1537140317621a9402130321043a7a97487a375a32173a0737032a37153717031))).map Grid.toRows)
private def box27686_29_gram2416_run0 : Option (Grid 12) := box27686_29_gram2416_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2416_run0_eq : (box27686_29_gram2415_left.bind (run row27686Orientation.signs 32 0x61752130321061a5b193a273827321734231a621762191402130321061a56175b38490a38173217350735031a62176212130321084a761a561752173703287a1a6217621a94021303210617575a390a381732173a0739143703287a1537140317621a9402130321043a7a97487a375a32173a0737032a37153717031)) = box27686_29_gram2416_run0 := by decide +kernel

private def box27686_29_gram2416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2416_run0.bind (run row27686Orientation.signs 30 0x61752130321061a5b193a273827321734231a621762191402130321061a56175b38490a38173217350735031a62176212130321084a761a561752173))).map Grid.toRows)
private def box27686_29_gram2416_run32 : Option (Grid 12) := box27686_29_gram2416_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2416_run32_eq : (box27686_29_gram2416_run0.bind (run row27686Orientation.signs 30 0x61752130321061a5b193a273827321734231a621762191402130321061a56175b38490a38173217350735031a62176212130321084a761a561752173)) = box27686_29_gram2416_run32 := by decide +kernel

private theorem box27686_29_gram2416_run : box27686_29_gram2415_left.bind (run row27686Orientation.signs 62 0x61752130321061a5b193a273827321734231a621762191402130321061a56175b38490a38173217350735031a62176212130321084a761a561752173703287a1a6217621a94021303210617575a390a381732173a0739143703287a1537140317621a9402130321043a7a97487a375a32173a0737032a37153717031) = box27686_29_gram2416_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x61752130321061a5b193a273827321734231a621762191402130321061a56175b38490a38173217350735031a62176212130321084a761a561752173703287a1a6217621a94021303210617575a390a381732173a0739143703287a1537140317621a9402130321043a7a97487a375a32173a0737032a37153717031 box27686_29_gram2416_run0_eq (box27686_29_gram2416_run32_eq)

private def box27686_29_gram2416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2416_run32 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2416_left : Option (Grid 12) := box27686_29_gram2416_leftRows.map Grid.ofRows
private theorem box27686_29_gram2416_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2416_run32 0 0 1 10 (136203488554297) false = box27686_29_gram2416_left := by decide +kernel

private def box27686_29_gram2416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2416_run32 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2416_right : Option (Grid 12) := box27686_29_gram2416_rightRows.map Grid.ofRows
private theorem box27686_29_gram2416_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2416_run32 0 0 1 10 (136203488554297) true = box27686_29_gram2416_right := by decide +kernel

private def box27686_29_gram2417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2416_left.bind (run row27686Orientation.signs 24 0x21b6b264b493b193b283b371b17661a56475b794b162b78164719731a6217621914061a590a3817387a154a1a051a621))).map Grid.toRows)
private def box27686_29_gram2417_run0 : Option (Grid 12) := box27686_29_gram2417_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2417_run0_eq : (box27686_29_gram2416_left.bind (run row27686Orientation.signs 24 0x21b6b264b493b193b283b371b17661a56475b794b162b78164719731a6217621914061a590a3817387a154a1a051a621)) = box27686_29_gram2417_run0 := by decide +kernel

private theorem box27686_29_gram2417_run : box27686_29_gram2416_left.bind (run row27686Orientation.signs 24 0x21b6b264b493b193b283b371b17661a56475b794b162b78164719731a6217621914061a590a3817387a154a1a051a621) = box27686_29_gram2417_run0 :=
  box27686_29_gram2417_run0_eq

def box27686_29_gram2417 : Tree 12 := .close 24 0x21b6b264b493b193b283b371b17661a56475b794b162b78164719731a6217621914061a590a3817387a154a1a051a621
private theorem box27686_29_gram2417_checked : box27686_29_gram2417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2416_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2417_run (by decide +kernel)

private def box27686_29_gram2418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2416_right.bind (run row27686Orientation.signs 32 0xb753b562b281b271b7617621b17661a5b794b193827352739143b162b781537153419731a62143a761a56175b38487a375a3a273817384a287a154a182a1a471a371a621))).map Grid.toRows)
private def box27686_29_gram2418_run0 : Option (Grid 12) := box27686_29_gram2418_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2418_run0_eq : (box27686_29_gram2416_right.bind (run row27686Orientation.signs 32 0xb753b562b281b271b7617621b17661a5b794b193827352739143b162b781537153419731a62143a761a56175b38487a375a3a273817384a287a154a182a1a471a371a621)) = box27686_29_gram2418_run0 := by decide +kernel

private def box27686_29_gram2418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2418_run0.bind (run row27686Orientation.signs 2 0xb753b562))).map Grid.toRows)
private def box27686_29_gram2418_run32 : Option (Grid 12) := box27686_29_gram2418_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2418_run32_eq : (box27686_29_gram2418_run0.bind (run row27686Orientation.signs 2 0xb753b562)) = box27686_29_gram2418_run32 := by decide +kernel

private theorem box27686_29_gram2418_run : box27686_29_gram2416_right.bind (run row27686Orientation.signs 34 0xb753b562b281b271b7617621b17661a5b794b193827352739143b162b781537153419731a62143a761a56175b38487a375a3a273817384a287a154a182a1a471a371a621) = box27686_29_gram2418_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb753b562b281b271b7617621b17661a5b794b193827352739143b162b781537153419731a62143a761a56175b38487a375a3a273817384a287a154a182a1a471a371a621 box27686_29_gram2418_run0_eq (box27686_29_gram2418_run32_eq)

def box27686_29_gram2418 : Tree 12 := .close 34 0xb753b562b281b271b7617621b17661a5b794b193827352739143b162b781537153419731a62143a761a56175b38487a375a3a273817384a287a154a182a1a471a371a621
private theorem box27686_29_gram2418_checked : box27686_29_gram2418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2416_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2418_run (by decide +kernel)

def box27686_29_gram2416 : Tree 12 := .split 62 0x61752130321061a5b193a273827321734231a621762191402130321061a56175b38490a38173217350735031a62176212130321084a761a561752173703287a1a6217621a94021303210617575a390a381732173a0739143703287a1537140317621a9402130321043a7a97487a375a32173a0737032a37153717031 1 10 (136203488554297) box27686_29_gram2417 box27686_29_gram2418
private theorem box27686_29_gram2416_checked : box27686_29_gram2416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2415_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2416_run box27686_29_gram2416_left_eq box27686_29_gram2416_right_eq box27686_29_gram2417_checked box27686_29_gram2418_checked

private def box27686_29_gram2419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2415_right.bind (run row27686Orientation.signs 21 0x42738173217321303210a273827321739731423140312130321043a787a321739143a072a37143717031))).map Grid.toRows)
private def box27686_29_gram2419_run0 : Option (Grid 12) := box27686_29_gram2419_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2419_run0_eq : (box27686_29_gram2415_right.bind (run row27686Orientation.signs 21 0x42738173217321303210a273827321739731423140312130321043a787a321739143a072a37143717031)) = box27686_29_gram2419_run0 := by decide +kernel

private theorem box27686_29_gram2419_run : box27686_29_gram2415_right.bind (run row27686Orientation.signs 21 0x42738173217321303210a273827321739731423140312130321043a787a321739143a072a37143717031) = box27686_29_gram2419_run0 :=
  box27686_29_gram2419_run0_eq

private def box27686_29_gram2419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2419_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2419_left : Option (Grid 12) := box27686_29_gram2419_leftRows.map Grid.ofRows
private theorem box27686_29_gram2419_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2419_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2419_left := by decide +kernel

private def box27686_29_gram2419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2419_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2419_right : Option (Grid 12) := box27686_29_gram2419_rightRows.map Grid.ofRows
private theorem box27686_29_gram2419_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2419_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2419_right := by decide +kernel

private def box27686_29_gram2420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2419_left.bind (run row27686Orientation.signs 10 0x61a5a62184a7617595745341762187a175a154a1))).map Grid.toRows)
private def box27686_29_gram2420_run0 : Option (Grid 12) := box27686_29_gram2420_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2420_run0_eq : (box27686_29_gram2419_left.bind (run row27686Orientation.signs 10 0x61a5a62184a7617595745341762187a175a154a1)) = box27686_29_gram2420_run0 := by decide +kernel

private theorem box27686_29_gram2420_run : box27686_29_gram2419_left.bind (run row27686Orientation.signs 10 0x61a5a62184a7617595745341762187a175a154a1) = box27686_29_gram2420_run0 :=
  box27686_29_gram2420_run0_eq

private def box27686_29_gram2420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2420_run0 0 0 1 7 (-34842497851675) false).map Grid.toRows)
private def box27686_29_gram2420_left : Option (Grid 12) := box27686_29_gram2420_leftRows.map Grid.ofRows
private theorem box27686_29_gram2420_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2420_run0 0 0 1 7 (-34842497851675) false = box27686_29_gram2420_left := by decide +kernel

private def box27686_29_gram2420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2420_run0 0 0 1 7 (-34842497851675) true).map Grid.toRows)
private def box27686_29_gram2420_right : Option (Grid 12) := box27686_29_gram2420_rightRows.map Grid.ofRows
private theorem box27686_29_gram2420_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2420_run0 0 0 1 7 (-34842497851675) true = box27686_29_gram2420_right := by decide +kernel

private def box27686_29_gram2421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2420_left.bind (run row27686Orientation.signs 32 0x816286b1826186b996b898b6b1766175b79482a3b193a27382738173b16296718671973176219840321084a76175b38487a380a32173a0739143904375a1b781a37143717031))).map Grid.toRows)
private def box27686_29_gram2421_run0 : Option (Grid 12) := box27686_29_gram2421_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2421_run0_eq : (box27686_29_gram2420_left.bind (run row27686Orientation.signs 32 0x816286b1826186b996b898b6b1766175b79482a3b193a27382738173b16296718671973176219840321084a76175b38487a380a32173a0739143904375a1b781a37143717031)) = box27686_29_gram2421_run0 := by decide +kernel

private def box27686_29_gram2421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2421_run0.bind (run row27686Orientation.signs 3 0x816286b18261))).map Grid.toRows)
private def box27686_29_gram2421_run32 : Option (Grid 12) := box27686_29_gram2421_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2421_run32_eq : (box27686_29_gram2421_run0.bind (run row27686Orientation.signs 3 0x816286b18261)) = box27686_29_gram2421_run32 := by decide +kernel

private theorem box27686_29_gram2421_run : box27686_29_gram2420_left.bind (run row27686Orientation.signs 35 0x816286b1826186b996b898b6b1766175b79482a3b193a27382738173b16296718671973176219840321084a76175b38487a380a32173a0739143904375a1b781a37143717031) = box27686_29_gram2421_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x816286b1826186b996b898b6b1766175b79482a3b193a27382738173b16296718671973176219840321084a76175b38487a380a32173a0739143904375a1b781a37143717031 box27686_29_gram2421_run0_eq (box27686_29_gram2421_run32_eq)

def box27686_29_gram2421 : Tree 12 := .close 35 0x816286b1826186b996b898b6b1766175b79482a3b193a27382738173b16296718671973176219840321084a76175b38487a380a32173a0739143904375a1b781a37143717031
private theorem box27686_29_gram2421_checked : box27686_29_gram2421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2420_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2421_run (by decide +kernel)

private def box27686_29_gram2422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2420_right.bind (run row27686Orientation.signs 22 0x76537632321063b9b3769675b794b384957484a321739753954375a1b781a4715471a3716371537143717621))).map Grid.toRows)
private def box27686_29_gram2422_run0 : Option (Grid 12) := box27686_29_gram2422_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2422_run0_eq : (box27686_29_gram2420_right.bind (run row27686Orientation.signs 22 0x76537632321063b9b3769675b794b384957484a321739753954375a1b781a4715471a3716371537143717621)) = box27686_29_gram2422_run0 := by decide +kernel

private theorem box27686_29_gram2422_run : box27686_29_gram2420_right.bind (run row27686Orientation.signs 22 0x76537632321063b9b3769675b794b384957484a321739753954375a1b781a4715471a3716371537143717621) = box27686_29_gram2422_run0 :=
  box27686_29_gram2422_run0_eq

def box27686_29_gram2422 : Tree 12 := .close 22 0x76537632321063b9b3769675b794b384957484a321739753954375a1b781a4715471a3716371537143717621
private theorem box27686_29_gram2422_checked : box27686_29_gram2422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2420_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2422_run (by decide +kernel)

def box27686_29_gram2420 : Tree 12 := .split 10 0x61a5a62184a7617595745341762187a175a154a1 1 7 (-34842497851675) box27686_29_gram2421 box27686_29_gram2422
private theorem box27686_29_gram2420_checked : box27686_29_gram2420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2419_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2420_run box27686_29_gram2420_left_eq box27686_29_gram2420_right_eq box27686_29_gram2421_checked box27686_29_gram2422_checked

private def box27686_29_gram2423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2419_right.bind (run row27686Orientation.signs 32 0xb763b753b56263527632b281b371b761213063b9b17661a5b375b175b794b194b184b764b2644231a621762132a0b49064909640213061a56475b06575a390a3b493b083b573a2738273527381732173807350736352605287a1b7816471537197315031a621762132a0a940213061a56175b794b38475a390a380a3b193a273527381732173914387a153715341a0314031a621762132a0a94084a743a761a5b38487a3a2738173507384a287a175a154a182a1a471a371a031a621))).map Grid.toRows)
private def box27686_29_gram2423_run0 : Option (Grid 12) := box27686_29_gram2423_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2423_run0_eq : (box27686_29_gram2419_right.bind (run row27686Orientation.signs 32 0xb763b753b56263527632b281b371b761213063b9b17661a5b375b175b794b194b184b764b2644231a621762132a0b49064909640213061a56475b06575a390a3b493b083b573a2738273527381732173807350736352605287a1b7816471537197315031a621762132a0a940213061a56175b794b38475a390a380a3b193a273527381732173914387a153715341a0314031a621762132a0a94084a743a761a5b38487a3a2738173507384a287a175a154a182a1a471a371a031a621)) = box27686_29_gram2423_run0 := by decide +kernel

private def box27686_29_gram2423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2423_run0.bind (run row27686Orientation.signs 32 0xb763b753b56263527632b281b371b761213063b9b17661a5b375b175b794b194b184b764b2644231a621762132a0b49064909640213061a56475b06575a390a3b493b083b573a2738273527381732173807350736352605287a1b7816471537197315031a621762132a0a940213061a56175b794b38475a390a380a3))).map Grid.toRows)
private def box27686_29_gram2423_run32 : Option (Grid 12) := box27686_29_gram2423_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2423_run32_eq : (box27686_29_gram2423_run0.bind (run row27686Orientation.signs 32 0xb763b753b56263527632b281b371b761213063b9b17661a5b375b175b794b194b184b764b2644231a621762132a0b49064909640213061a56475b06575a390a3b493b083b573a2738273527381732173807350736352605287a1b7816471537197315031a621762132a0a940213061a56175b794b38475a390a380a3)) = box27686_29_gram2423_run32 := by decide +kernel

private def box27686_29_gram2423_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2423_run32.bind (run row27686Orientation.signs 30 0xb763b753b56263527632b281b371b761213063b9b17661a5b375b175b794b194b184b764b2644231a621762132a0b49064909640213061a56475b065))).map Grid.toRows)
private def box27686_29_gram2423_run64 : Option (Grid 12) := box27686_29_gram2423_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2423_run64_eq : (box27686_29_gram2423_run32.bind (run row27686Orientation.signs 30 0xb763b753b56263527632b281b371b761213063b9b17661a5b375b175b794b194b184b764b2644231a621762132a0b49064909640213061a56475b065)) = box27686_29_gram2423_run64 := by decide +kernel

private theorem box27686_29_gram2423_run : box27686_29_gram2419_right.bind (run row27686Orientation.signs 94 0xb763b753b56263527632b281b371b761213063b9b17661a5b375b175b794b194b184b764b2644231a621762132a0b49064909640213061a56475b06575a390a3b493b083b573a2738273527381732173807350736352605287a1b7816471537197315031a621762132a0a940213061a56175b794b38475a390a380a3b193a273527381732173914387a153715341a0314031a621762132a0a94084a743a761a5b38487a3a2738173507384a287a175a154a182a1a471a371a031a621) = box27686_29_gram2423_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0xb763b753b56263527632b281b371b761213063b9b17661a5b375b175b794b194b184b764b2644231a621762132a0b49064909640213061a56475b06575a390a3b493b083b573a2738273527381732173807350736352605287a1b7816471537197315031a621762132a0a940213061a56175b794b38475a390a380a3b193a273527381732173914387a153715341a0314031a621762132a0a94084a743a761a5b38487a3a2738173507384a287a175a154a182a1a471a371a031a621 box27686_29_gram2423_run0_eq (run_from_eq row27686Orientation.signs 32 30 0xb763b753b56263527632b281b371b761213063b9b17661a5b375b175b794b194b184b764b2644231a621762132a0b49064909640213061a56475b06575a390a3b493b083b573a2738273527381732173807350736352605287a1b7816471537197315031a621762132a0a940213061a56175b794b38475a390a380a3 box27686_29_gram2423_run32_eq (box27686_29_gram2423_run64_eq))

def box27686_29_gram2423 : Tree 12 := .close 94 0xb763b753b56263527632b281b371b761213063b9b17661a5b375b175b794b194b184b764b2644231a621762132a0b49064909640213061a56475b06575a390a3b493b083b573a2738273527381732173807350736352605287a1b7816471537197315031a621762132a0a940213061a56175b794b38475a390a380a3b193a273527381732173914387a153715341a0314031a621762132a0a94084a743a761a5b38487a3a2738173507384a287a175a154a182a1a471a371a031a621
private theorem box27686_29_gram2423_checked : box27686_29_gram2423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2419_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2423_run (by decide +kernel)

def box27686_29_gram2419 : Tree 12 := .split 21 0x42738173217321303210a273827321739731423140312130321043a787a321739143a072a37143717031 1 10 (136203488554297) box27686_29_gram2420 box27686_29_gram2423
private theorem box27686_29_gram2419_checked : box27686_29_gram2419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2415_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2419_run box27686_29_gram2419_left_eq box27686_29_gram2419_right_eq box27686_29_gram2420_checked box27686_29_gram2423_checked

def box27686_29_gram2415 : Tree 12 := .split 13 0x64a16471a621617521734031762143a7617575a1a47143717621 3 7 (39001679325525) box27686_29_gram2416 box27686_29_gram2419
private theorem box27686_29_gram2415_checked : box27686_29_gram2415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2399_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2415_run box27686_29_gram2415_left_eq box27686_29_gram2415_right_eq box27686_29_gram2416_checked box27686_29_gram2419_checked

def box27686_29_gram2399 : Tree 12 := .split 2 0x765361a5 1 7 (-40357871039510) box27686_29_gram2400 box27686_29_gram2415
theorem box27686_29_gram2399_checked : box27686_29_gram2399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2381_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2399_run box27686_29_gram2399_left_eq box27686_29_gram2399_right_eq box27686_29_gram2400_checked box27686_29_gram2415_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
