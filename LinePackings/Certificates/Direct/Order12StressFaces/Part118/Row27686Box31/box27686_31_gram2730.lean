module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram2730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2729_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_31_gram2730_run0 : Option (Grid 12) := box27686_31_gram2730_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2730_run0_eq : (box27686_31_gram2729_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_31_gram2730_run0 := by decide +kernel

private theorem box27686_31_gram2730_run : box27686_31_gram2729_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_31_gram2730_run0 :=
  box27686_31_gram2730_run0_eq

private def box27686_31_gram2730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2730_run0 0 0 3 7 (39811208868844) false).map Grid.toRows)
private def box27686_31_gram2730_left : Option (Grid 12) := box27686_31_gram2730_leftRows.map Grid.ofRows
private theorem box27686_31_gram2730_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2730_run0 0 0 3 7 (39811208868844) false = box27686_31_gram2730_left := by decide +kernel

private def box27686_31_gram2730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2730_run0 0 0 3 7 (39811208868844) true).map Grid.toRows)
private def box27686_31_gram2730_right : Option (Grid 12) := box27686_31_gram2730_rightRows.map Grid.ofRows
private theorem box27686_31_gram2730_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2730_run0 0 0 3 7 (39811208868844) true = box27686_31_gram2730_right := by decide +kernel

private def box27686_31_gram2731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2730_left.bind (run row27686Orientation.signs 2 0x43717031))).map Grid.toRows)
private def box27686_31_gram2731_run0 : Option (Grid 12) := box27686_31_gram2731_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2731_run0_eq : (box27686_31_gram2730_left.bind (run row27686Orientation.signs 2 0x43717031)) = box27686_31_gram2731_run0 := by decide +kernel

private theorem box27686_31_gram2731_run : box27686_31_gram2730_left.bind (run row27686Orientation.signs 2 0x43717031) = box27686_31_gram2731_run0 :=
  box27686_31_gram2731_run0_eq

private def box27686_31_gram2731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2731_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2731_left : Option (Grid 12) := box27686_31_gram2731_leftRows.map Grid.ofRows
private theorem box27686_31_gram2731_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2731_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2731_left := by decide +kernel

private def box27686_31_gram2731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2731_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2731_right : Option (Grid 12) := box27686_31_gram2731_rightRows.map Grid.ofRows
private theorem box27686_31_gram2731_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2731_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2731_right := by decide +kernel

private def box27686_31_gram2732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2731_left.bind (run row27686Orientation.signs 17 0x321061a5217387a1a6213210a2738173217387a1321021734031321087a32173a371))).map Grid.toRows)
private def box27686_31_gram2732_run0 : Option (Grid 12) := box27686_31_gram2732_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2732_run0_eq : (box27686_31_gram2731_left.bind (run row27686Orientation.signs 17 0x321061a5217387a1a6213210a2738173217387a1321021734031321087a32173a371)) = box27686_31_gram2732_run0 := by decide +kernel

private theorem box27686_31_gram2732_run : box27686_31_gram2731_left.bind (run row27686Orientation.signs 17 0x321061a5217387a1a6213210a2738173217387a1321021734031321087a32173a371) = box27686_31_gram2732_run0 :=
  box27686_31_gram2732_run0_eq

private def box27686_31_gram2732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2732_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2732_left : Option (Grid 12) := box27686_31_gram2732_leftRows.map Grid.ofRows
private theorem box27686_31_gram2732_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2732_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram2732_left := by decide +kernel

private def box27686_31_gram2732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2732_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2732_right : Option (Grid 12) := box27686_31_gram2732_rightRows.map Grid.ofRows
private theorem box27686_31_gram2732_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2732_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram2732_right := by decide +kernel

private def box27686_31_gram2733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2732_left.bind (run row27686Orientation.signs 22 0x86b996b898b698739671867197317621984084a7617587a380a381732173a073914375a1a471a37143717621))).map Grid.toRows)
private def box27686_31_gram2733_run0 : Option (Grid 12) := box27686_31_gram2733_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2733_run0_eq : (box27686_31_gram2732_left.bind (run row27686Orientation.signs 22 0x86b996b898b698739671867197317621984084a7617587a380a381732173a073914375a1a471a37143717621)) = box27686_31_gram2733_run0 := by decide +kernel

private theorem box27686_31_gram2733_run : box27686_31_gram2732_left.bind (run row27686Orientation.signs 22 0x86b996b898b698739671867197317621984084a7617587a380a381732173a073914375a1a471a37143717621) = box27686_31_gram2733_run0 :=
  box27686_31_gram2733_run0_eq

def box27686_31_gram2733 : Tree 12 := .close 22 0x86b996b898b698739671867197317621984084a7617587a380a381732173a073914375a1a471a37143717621
private theorem box27686_31_gram2733_checked : box27686_31_gram2733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2732_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2733_run (by decide +kernel)

private def box27686_31_gram2734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2732_right.bind (run row27686Orientation.signs 32 0x61b8b19898b6b17661a56175b794b193b792b1629731a6218621762192a0a9409840914086b998b6b29661a56175b38482a390a3a273827381732173807382a19671867197314031a621762192a032a0a940984084a7617587a381732173a0738073914387a175a1a471a371437170317621))).map Grid.toRows)
private def box27686_31_gram2734_run0 : Option (Grid 12) := box27686_31_gram2734_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2734_run0_eq : (box27686_31_gram2732_right.bind (run row27686Orientation.signs 32 0x61b8b19898b6b17661a56175b794b193b792b1629731a6218621762192a0a9409840914086b998b6b29661a56175b38482a390a3a273827381732173807382a19671867197314031a621762192a032a0a940984084a7617587a381732173a0738073914387a175a1a471a371437170317621)) = box27686_31_gram2734_run0 := by decide +kernel

private def box27686_31_gram2734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2734_run0.bind (run row27686Orientation.signs 25 0x61b8b19898b6b17661a56175b794b193b792b1629731a6218621762192a0a9409840914086b998b6b29661a56175b38482a3))).map Grid.toRows)
private def box27686_31_gram2734_run32 : Option (Grid 12) := box27686_31_gram2734_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2734_run32_eq : (box27686_31_gram2734_run0.bind (run row27686Orientation.signs 25 0x61b8b19898b6b17661a56175b794b193b792b1629731a6218621762192a0a9409840914086b998b6b29661a56175b38482a3)) = box27686_31_gram2734_run32 := by decide +kernel

private theorem box27686_31_gram2734_run : box27686_31_gram2732_right.bind (run row27686Orientation.signs 57 0x61b8b19898b6b17661a56175b794b193b792b1629731a6218621762192a0a9409840914086b998b6b29661a56175b38482a390a3a273827381732173807382a19671867197314031a621762192a032a0a940984084a7617587a381732173a0738073914387a175a1a471a371437170317621) = box27686_31_gram2734_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x61b8b19898b6b17661a56175b794b193b792b1629731a6218621762192a0a9409840914086b998b6b29661a56175b38482a390a3a273827381732173807382a19671867197314031a621762192a032a0a940984084a7617587a381732173a0738073914387a175a1a471a371437170317621 box27686_31_gram2734_run0_eq (box27686_31_gram2734_run32_eq)

def box27686_31_gram2734 : Tree 12 := .close 57 0x61b8b19898b6b17661a56175b794b193b792b1629731a6218621762192a0a9409840914086b998b6b29661a56175b38482a390a3a273827381732173807382a19671867197314031a621762192a032a0a940984084a7617587a381732173a0738073914387a175a1a471a371437170317621
private theorem box27686_31_gram2734_checked : box27686_31_gram2734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2732_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2734_run (by decide +kernel)

def box27686_31_gram2732 : Tree 12 := .split 17 0x321061a5217387a1a6213210a2738173217387a1321021734031321087a32173a371 1 7 (-46737551794285) box27686_31_gram2733 box27686_31_gram2734
private theorem box27686_31_gram2732_checked : box27686_31_gram2732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2731_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2732_run box27686_31_gram2732_left_eq box27686_31_gram2732_right_eq box27686_31_gram2733_checked box27686_31_gram2734_checked

private def box27686_31_gram2735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2731_right.bind (run row27686Orientation.signs 26 0x8273217332a061a5b384a273a0515031a62191403210a2738173217350735371a0314031321084a787a3217387a175a1a471a371))).map Grid.toRows)
private def box27686_31_gram2735_run0 : Option (Grid 12) := box27686_31_gram2735_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2735_run0_eq : (box27686_31_gram2731_right.bind (run row27686Orientation.signs 26 0x8273217332a061a5b384a273a0515031a62191403210a2738173217350735371a0314031321084a787a3217387a175a1a471a371)) = box27686_31_gram2735_run0 := by decide +kernel

private theorem box27686_31_gram2735_run : box27686_31_gram2731_right.bind (run row27686Orientation.signs 26 0x8273217332a061a5b384a273a0515031a62191403210a2738173217350735371a0314031321084a787a3217387a175a1a471a371) = box27686_31_gram2735_run0 :=
  box27686_31_gram2735_run0_eq

private def box27686_31_gram2735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2735_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2735_left : Option (Grid 12) := box27686_31_gram2735_leftRows.map Grid.ofRows
private theorem box27686_31_gram2735_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2735_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram2735_left := by decide +kernel

private def box27686_31_gram2735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2735_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2735_right : Option (Grid 12) := box27686_31_gram2735_rightRows.map Grid.ofRows
private theorem box27686_31_gram2735_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2735_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram2735_right := by decide +kernel

private def box27686_31_gram2736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2735_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b17661a5b794b193b792b16296719731a621862176219840914086b998b6b2966175b38490a3a273827381732173807387a196718471a05170519731503140318621762192a032a0a940984084a7617587a3a27381732173a07380739143904375a1a471a3715371437170317621))).map Grid.toRows)
private def box27686_31_gram2736_run0 : Option (Grid 12) := box27686_31_gram2736_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2736_run0_eq : (box27686_31_gram2735_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b17661a5b794b193b792b16296719731a621862176219840914086b998b6b2966175b38490a3a273827381732173807387a196718471a05170519731503140318621762192a032a0a940984084a7617587a3a27381732173a07380739143904375a1a471a3715371437170317621)) = box27686_31_gram2736_run0 := by decide +kernel

private def box27686_31_gram2736_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2736_run0.bind (run row27686Orientation.signs 26 0x61b8b19898b6b17661a5b794b193b792b16296719731a621862176219840914086b998b6b2966175b38490a3a273827381732173))).map Grid.toRows)
private def box27686_31_gram2736_run32 : Option (Grid 12) := box27686_31_gram2736_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2736_run32_eq : (box27686_31_gram2736_run0.bind (run row27686Orientation.signs 26 0x61b8b19898b6b17661a5b794b193b792b16296719731a621862176219840914086b998b6b2966175b38490a3a273827381732173)) = box27686_31_gram2736_run32 := by decide +kernel

private theorem box27686_31_gram2736_run : box27686_31_gram2735_left.bind (run row27686Orientation.signs 58 0x61b8b19898b6b17661a5b794b193b792b16296719731a621862176219840914086b998b6b2966175b38490a3a273827381732173807387a196718471a05170519731503140318621762192a032a0a940984084a7617587a3a27381732173a07380739143904375a1a471a3715371437170317621) = box27686_31_gram2736_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x61b8b19898b6b17661a5b794b193b792b16296719731a621862176219840914086b998b6b2966175b38490a3a273827381732173807387a196718471a05170519731503140318621762192a032a0a940984084a7617587a3a27381732173a07380739143904375a1a471a3715371437170317621 box27686_31_gram2736_run0_eq (box27686_31_gram2736_run32_eq)

def box27686_31_gram2736 : Tree 12 := .close 58 0x61b8b19898b6b17661a5b794b193b792b16296719731a621862176219840914086b998b6b2966175b38490a3a273827381732173807387a196718471a05170519731503140318621762192a032a0a940984084a7617587a3a27381732173a07380739143904375a1a471a3715371437170317621
private theorem box27686_31_gram2736_checked : box27686_31_gram2736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2735_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2736_run (by decide +kernel)

private def box27686_31_gram2737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2735_right.bind (run row27686Orientation.signs 32 0x21b6b17661a56175b265b794b593b193b283827352732173b162b342427197314231a621762132a0b49095409140b296b06590a3b083b573a2732173807350739543605282a1b781967154715371a051973150314031762192a032a0a9406175b794b384957487a384a3b193a273527381732173a073507391439043607287a175a154a1a471a37153714371973170317621))).map Grid.toRows)
private def box27686_31_gram2737_run0 : Option (Grid 12) := box27686_31_gram2737_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2737_run0_eq : (box27686_31_gram2735_right.bind (run row27686Orientation.signs 32 0x21b6b17661a56175b265b794b593b193b283827352732173b162b342427197314231a621762132a0b49095409140b296b06590a3b083b573a2732173807350739543605282a1b781967154715371a051973150314031762192a032a0a9406175b794b384957487a384a3b193a273527381732173a073507391439043607287a175a154a1a471a37153714371973170317621)) = box27686_31_gram2737_run0 := by decide +kernel

private def box27686_31_gram2737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2737_run0.bind (run row27686Orientation.signs 32 0x21b6b17661a56175b265b794b593b193b283827352732173b162b342427197314231a621762132a0b49095409140b296b06590a3b083b573a2732173807350739543605282a1b781967154715371a0519731))).map Grid.toRows)
private def box27686_31_gram2737_run32 : Option (Grid 12) := box27686_31_gram2737_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2737_run32_eq : (box27686_31_gram2737_run0.bind (run row27686Orientation.signs 32 0x21b6b17661a56175b265b794b593b193b283827352732173b162b342427197314231a621762132a0b49095409140b296b06590a3b083b573a2732173807350739543605282a1b781967154715371a0519731)) = box27686_31_gram2737_run32 := by decide +kernel

private def box27686_31_gram2737_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2737_run32.bind (run row27686Orientation.signs 9 0x21b6b17661a56175b265b794b593b193b283))).map Grid.toRows)
private def box27686_31_gram2737_run64 : Option (Grid 12) := box27686_31_gram2737_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2737_run64_eq : (box27686_31_gram2737_run32.bind (run row27686Orientation.signs 9 0x21b6b17661a56175b265b794b593b193b283)) = box27686_31_gram2737_run64 := by decide +kernel

private theorem box27686_31_gram2737_run : box27686_31_gram2735_right.bind (run row27686Orientation.signs 73 0x21b6b17661a56175b265b794b593b193b283827352732173b162b342427197314231a621762132a0b49095409140b296b06590a3b083b573a2732173807350739543605282a1b781967154715371a051973150314031762192a032a0a9406175b794b384957487a384a3b193a273527381732173a073507391439043607287a175a154a1a471a37153714371973170317621) = box27686_31_gram2737_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x21b6b17661a56175b265b794b593b193b283827352732173b162b342427197314231a621762132a0b49095409140b296b06590a3b083b573a2732173807350739543605282a1b781967154715371a051973150314031762192a032a0a9406175b794b384957487a384a3b193a273527381732173a073507391439043607287a175a154a1a471a37153714371973170317621 box27686_31_gram2737_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x21b6b17661a56175b265b794b593b193b283827352732173b162b342427197314231a621762132a0b49095409140b296b06590a3b083b573a2732173807350739543605282a1b781967154715371a0519731 box27686_31_gram2737_run32_eq (box27686_31_gram2737_run64_eq))

def box27686_31_gram2737 : Tree 12 := .close 73 0x21b6b17661a56175b265b794b593b193b283827352732173b162b342427197314231a621762132a0b49095409140b296b06590a3b083b573a2732173807350739543605282a1b781967154715371a051973150314031762192a032a0a9406175b794b384957487a384a3b193a273527381732173a073507391439043607287a175a154a1a471a37153714371973170317621
private theorem box27686_31_gram2737_checked : box27686_31_gram2737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2735_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2737_run (by decide +kernel)

def box27686_31_gram2735 : Tree 12 := .split 26 0x8273217332a061a5b384a273a0515031a62191403210a2738173217350735371a0314031321084a787a3217387a175a1a471a371 1 7 (-46737551794285) box27686_31_gram2736 box27686_31_gram2737
private theorem box27686_31_gram2735_checked : box27686_31_gram2735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2731_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2735_run box27686_31_gram2735_left_eq box27686_31_gram2735_right_eq box27686_31_gram2736_checked box27686_31_gram2737_checked

def box27686_31_gram2731 : Tree 12 := .split 2 0x43717031 1 10 (136869301531349) box27686_31_gram2732 box27686_31_gram2735
private theorem box27686_31_gram2731_checked : box27686_31_gram2731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2730_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2731_run box27686_31_gram2731_left_eq box27686_31_gram2731_right_eq box27686_31_gram2732_checked box27686_31_gram2735_checked

private theorem box27686_31_gram2738_run : box27686_31_gram2730_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2730_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2730_right

private def box27686_31_gram2738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2730_right 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2738_left : Option (Grid 12) := box27686_31_gram2738_leftRows.map Grid.ofRows
private theorem box27686_31_gram2738_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2730_right 0 0 1 10 (136869301531349) false = box27686_31_gram2738_left := by decide +kernel

private def box27686_31_gram2738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2730_right 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2738_right : Option (Grid 12) := box27686_31_gram2738_rightRows.map Grid.ofRows
private theorem box27686_31_gram2738_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2730_right 0 0 1 10 (136869301531349) true = box27686_31_gram2738_right := by decide +kernel

private def box27686_31_gram2739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2738_left.bind (run row27686Orientation.signs 15 0x87a1321061a52173a621321021733210a27321734031321043a787a32173))).map Grid.toRows)
private def box27686_31_gram2739_run0 : Option (Grid 12) := box27686_31_gram2739_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2739_run0_eq : (box27686_31_gram2738_left.bind (run row27686Orientation.signs 15 0x87a1321061a52173a621321021733210a27321734031321043a787a32173)) = box27686_31_gram2739_run0 := by decide +kernel

private theorem box27686_31_gram2739_run : box27686_31_gram2738_left.bind (run row27686Orientation.signs 15 0x87a1321061a52173a621321021733210a27321734031321043a787a32173) = box27686_31_gram2739_run0 :=
  box27686_31_gram2739_run0_eq

private def box27686_31_gram2739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2739_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2739_left : Option (Grid 12) := box27686_31_gram2739_leftRows.map Grid.ofRows
private theorem box27686_31_gram2739_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2739_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram2739_left := by decide +kernel

private def box27686_31_gram2739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2739_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2739_right : Option (Grid 12) := box27686_31_gram2739_rightRows.map Grid.ofRows
private theorem box27686_31_gram2739_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2739_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram2739_right := by decide +kernel

private def box27686_31_gram2740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2739_left.bind (run row27686Orientation.signs 26 0x63b996b8b39898b66375987396718671537197317621984084a781a7617587a380a32173a073914375a1a471a371437170317621))).map Grid.toRows)
private def box27686_31_gram2740_run0 : Option (Grid 12) := box27686_31_gram2740_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2740_run0_eq : (box27686_31_gram2739_left.bind (run row27686Orientation.signs 26 0x63b996b8b39898b66375987396718671537197317621984084a781a7617587a380a32173a073914375a1a471a371437170317621)) = box27686_31_gram2740_run0 := by decide +kernel

private theorem box27686_31_gram2740_run : box27686_31_gram2739_left.bind (run row27686Orientation.signs 26 0x63b996b8b39898b66375987396718671537197317621984084a781a7617587a380a32173a073914375a1a471a371437170317621) = box27686_31_gram2740_run0 :=
  box27686_31_gram2740_run0_eq

def box27686_31_gram2740 : Tree 12 := .close 26 0x63b996b8b39898b66375987396718671537197317621984084a781a7617587a380a32173a073914375a1a471a371437170317621
private theorem box27686_31_gram2740_checked : box27686_31_gram2740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2739_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2740_run (by decide +kernel)

private def box27686_31_gram2741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2739_right.bind (run row27686Orientation.signs 32 0x816281328261321086b996b898b6617582a3a27382732173967186719731762132a0984084a7617587a380a3a27381732173a07380739143904387a175a1a471a371437170317621))).map Grid.toRows)
private def box27686_31_gram2741_run0 : Option (Grid 12) := box27686_31_gram2741_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2741_run0_eq : (box27686_31_gram2739_right.bind (run row27686Orientation.signs 32 0x816281328261321086b996b898b6617582a3a27382732173967186719731762132a0984084a7617587a380a3a27381732173a07380739143904387a175a1a471a371437170317621)) = box27686_31_gram2741_run0 := by decide +kernel

private def box27686_31_gram2741_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2741_run0.bind (run row27686Orientation.signs 4 0x8162813282613210))).map Grid.toRows)
private def box27686_31_gram2741_run32 : Option (Grid 12) := box27686_31_gram2741_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2741_run32_eq : (box27686_31_gram2741_run0.bind (run row27686Orientation.signs 4 0x8162813282613210)) = box27686_31_gram2741_run32 := by decide +kernel

private theorem box27686_31_gram2741_run : box27686_31_gram2739_right.bind (run row27686Orientation.signs 36 0x816281328261321086b996b898b6617582a3a27382732173967186719731762132a0984084a7617587a380a3a27381732173a07380739143904387a175a1a471a371437170317621) = box27686_31_gram2741_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x816281328261321086b996b898b6617582a3a27382732173967186719731762132a0984084a7617587a380a3a27381732173a07380739143904387a175a1a471a371437170317621 box27686_31_gram2741_run0_eq (box27686_31_gram2741_run32_eq)

def box27686_31_gram2741 : Tree 12 := .close 36 0x816281328261321086b996b898b6617582a3a27382732173967186719731762132a0984084a7617587a380a3a27381732173a07380739143904387a175a1a471a371437170317621
private theorem box27686_31_gram2741_checked : box27686_31_gram2741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2739_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2741_run (by decide +kernel)

def box27686_31_gram2739 : Tree 12 := .split 15 0x87a1321061a52173a621321021733210a27321734031321043a787a32173 1 7 (-46737551794285) box27686_31_gram2740 box27686_31_gram2741
private theorem box27686_31_gram2739_checked : box27686_31_gram2739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2738_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2739_run box27686_31_gram2739_left_eq box27686_31_gram2739_right_eq box27686_31_gram2740_checked box27686_31_gram2741_checked

private def box27686_31_gram2742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2738_right.bind (run row27686Orientation.signs 31 0x61a5a62132a0a2738273217382a1a05132a0a2735073a051705132a0a2738173507387a1a051705150318173507353717051403143a787a375a1a471a371))).map Grid.toRows)
private def box27686_31_gram2742_run0 : Option (Grid 12) := box27686_31_gram2742_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2742_run0_eq : (box27686_31_gram2738_right.bind (run row27686Orientation.signs 31 0x61a5a62132a0a2738273217382a1a05132a0a2735073a051705132a0a2738173507387a1a051705150318173507353717051403143a787a375a1a471a371)) = box27686_31_gram2742_run0 := by decide +kernel

private theorem box27686_31_gram2742_run : box27686_31_gram2738_right.bind (run row27686Orientation.signs 31 0x61a5a62132a0a2738273217382a1a05132a0a2735073a051705132a0a2738173507387a1a051705150318173507353717051403143a787a375a1a471a371) = box27686_31_gram2742_run0 :=
  box27686_31_gram2742_run0_eq

private def box27686_31_gram2742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2742_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2742_left : Option (Grid 12) := box27686_31_gram2742_leftRows.map Grid.ofRows
private theorem box27686_31_gram2742_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2742_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram2742_left := by decide +kernel

private def box27686_31_gram2742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2742_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2742_right : Option (Grid 12) := box27686_31_gram2742_rightRows.map Grid.ofRows
private theorem box27686_31_gram2742_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2742_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram2742_right := by decide +kernel

private def box27686_31_gram2743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2742_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b1766175b794b193817398a2b792b16287a19671826197318621762192a0a940914086b998b6b2966175b38492a390a3a273827381732173a07387a19671a05170519731503140318621762132a0a940984084a7617587a3a27381732173a07380739143904375a1a471a37153714371705170317621))).map Grid.toRows)
private def box27686_31_gram2743_run0 : Option (Grid 12) := box27686_31_gram2743_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2743_run0_eq : (box27686_31_gram2742_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b1766175b794b193817398a2b792b16287a19671826197318621762192a0a940914086b998b6b2966175b38492a390a3a273827381732173a07387a19671a05170519731503140318621762132a0a940984084a7617587a3a27381732173a07380739143904375a1a471a37153714371705170317621)) = box27686_31_gram2743_run0 := by decide +kernel

private def box27686_31_gram2743_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2743_run0.bind (run row27686Orientation.signs 30 0x61b8b19898b6b1766175b794b193817398a2b792b16287a19671826197318621762192a0a940914086b998b6b2966175b38492a390a3a27382738173))).map Grid.toRows)
private def box27686_31_gram2743_run32 : Option (Grid 12) := box27686_31_gram2743_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2743_run32_eq : (box27686_31_gram2743_run0.bind (run row27686Orientation.signs 30 0x61b8b19898b6b1766175b794b193817398a2b792b16287a19671826197318621762192a0a940914086b998b6b2966175b38492a390a3a27382738173)) = box27686_31_gram2743_run32 := by decide +kernel

private theorem box27686_31_gram2743_run : box27686_31_gram2742_left.bind (run row27686Orientation.signs 62 0x61b8b19898b6b1766175b794b193817398a2b792b16287a19671826197318621762192a0a940914086b998b6b2966175b38492a390a3a273827381732173a07387a19671a05170519731503140318621762132a0a940984084a7617587a3a27381732173a07380739143904375a1a471a37153714371705170317621) = box27686_31_gram2743_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x61b8b19898b6b1766175b794b193817398a2b792b16287a19671826197318621762192a0a940914086b998b6b2966175b38492a390a3a273827381732173a07387a19671a05170519731503140318621762132a0a940984084a7617587a3a27381732173a07380739143904375a1a471a37153714371705170317621 box27686_31_gram2743_run0_eq (box27686_31_gram2743_run32_eq)

def box27686_31_gram2743 : Tree 12 := .close 62 0x61b8b19898b6b1766175b794b193817398a2b792b16287a19671826197318621762192a0a940914086b998b6b2966175b38492a390a3a273827381732173a07387a19671a05170519731503140318621762132a0a940984084a7617587a3a27381732173a07380739143904375a1a471a37153714371705170317621
private theorem box27686_31_gram2743_checked : box27686_31_gram2743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2742_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2743_run (by decide +kernel)

private def box27686_31_gram2744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2742_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598a282a196718621762192a0a94086b998b661a5617590a3a273827381732173a0739853954387a19671957154715371a0517051973150314031a6218621762132a0a940617587a38573a27381732173a073507391439043a07287a175a1a471a3715371437170317621))).map Grid.toRows)
private def box27686_31_gram2744_run0 : Option (Grid 12) := box27686_31_gram2744_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2744_run0_eq : (box27686_31_gram2742_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598a282a196718621762192a0a94086b998b661a5617590a3a273827381732173a0739853954387a19671957154715371a0517051973150314031a6218621762132a0a940617587a38573a27381732173a073507391439043a07287a175a1a471a3715371437170317621)) = box27686_31_gram2744_run0 := by decide +kernel

private def box27686_31_gram2744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2744_run0.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6637598a282a196718621762192a0a94086b998b661a5617590a3a273827381732173a0739853954387a19671))).map Grid.toRows)
private def box27686_31_gram2744_run32 : Option (Grid 12) := box27686_31_gram2744_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2744_run32_eq : (box27686_31_gram2744_run0.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6637598a282a196718621762192a0a94086b998b661a5617590a3a273827381732173a0739853954387a19671)) = box27686_31_gram2744_run32 := by decide +kernel

private theorem box27686_31_gram2744_run : box27686_31_gram2742_right.bind (run row27686Orientation.signs 58 0x63b996b8b39898b6637598a282a196718621762192a0a94086b998b661a5617590a3a273827381732173a0739853954387a19671957154715371a0517051973150314031a6218621762132a0a940617587a38573a27381732173a073507391439043a07287a175a1a471a3715371437170317621) = box27686_31_gram2744_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x63b996b8b39898b6637598a282a196718621762192a0a94086b998b661a5617590a3a273827381732173a0739853954387a19671957154715371a0517051973150314031a6218621762132a0a940617587a38573a27381732173a073507391439043a07287a175a1a471a3715371437170317621 box27686_31_gram2744_run0_eq (box27686_31_gram2744_run32_eq)

def box27686_31_gram2744 : Tree 12 := .close 58 0x63b996b8b39898b6637598a282a196718621762192a0a94086b998b661a5617590a3a273827381732173a0739853954387a19671957154715371a0517051973150314031a6218621762132a0a940617587a38573a27381732173a073507391439043a07287a175a1a471a3715371437170317621
private theorem box27686_31_gram2744_checked : box27686_31_gram2744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2742_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2744_run (by decide +kernel)

def box27686_31_gram2742 : Tree 12 := .split 31 0x61a5a62132a0a2738273217382a1a05132a0a2735073a051705132a0a2738173507387a1a051705150318173507353717051403143a787a375a1a471a371 1 7 (-46737551794285) box27686_31_gram2743 box27686_31_gram2744
private theorem box27686_31_gram2742_checked : box27686_31_gram2742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2738_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2742_run box27686_31_gram2742_left_eq box27686_31_gram2742_right_eq box27686_31_gram2743_checked box27686_31_gram2744_checked

def box27686_31_gram2738 : Tree 12 := .split 0 0x0 1 10 (136869301531349) box27686_31_gram2739 box27686_31_gram2742
private theorem box27686_31_gram2738_checked : box27686_31_gram2738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2730_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2738_run box27686_31_gram2738_left_eq box27686_31_gram2738_right_eq box27686_31_gram2739_checked box27686_31_gram2742_checked

def box27686_31_gram2730 : Tree 12 := .split 3 0x43a7a471a371 3 7 (39811208868844) box27686_31_gram2731 box27686_31_gram2738
theorem box27686_31_gram2730_checked : box27686_31_gram2730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2729_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2730_run box27686_31_gram2730_left_eq box27686_31_gram2730_right_eq box27686_31_gram2731_checked box27686_31_gram2738_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
