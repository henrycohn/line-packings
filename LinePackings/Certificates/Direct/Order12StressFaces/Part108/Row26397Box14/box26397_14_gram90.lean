module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box14.Bounds

/-! # Gram checks for row 26397 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26397_14_gram90_run : box26397_14_gram22_right.bind (run row26397Orientation.signs 0 0x0) = box26397_14_gram22_right :=
  run_from_zero row26397Orientation.signs 0 box26397_14_gram22_right

private def box26397_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram22_right 0 0 4 7 (-73916127129659) false).map Grid.toRows)
private def box26397_14_gram90_left : Option (Grid 12) := box26397_14_gram90_leftRows.map Grid.ofRows
private theorem box26397_14_gram90_left_eq : splitChild? row26397Orientation.signs box26397_14_gram22_right 0 0 4 7 (-73916127129659) false = box26397_14_gram90_left := by decide +kernel

private def box26397_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram22_right 0 0 4 7 (-73916127129659) true).map Grid.toRows)
private def box26397_14_gram90_right : Option (Grid 12) := box26397_14_gram90_rightRows.map Grid.ofRows
private theorem box26397_14_gram90_right_eq : splitChild? row26397Orientation.signs box26397_14_gram22_right 0 0 4 7 (-73916127129659) true = box26397_14_gram90_right := by decide +kernel

private theorem box26397_14_gram91_run : box26397_14_gram90_left.bind (run row26397Orientation.signs 0 0x0) = box26397_14_gram90_left :=
  run_from_zero row26397Orientation.signs 0 box26397_14_gram90_left

private def box26397_14_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram90_left 0 0 2 4 (-67019078529360) false).map Grid.toRows)
private def box26397_14_gram91_left : Option (Grid 12) := box26397_14_gram91_leftRows.map Grid.ofRows
private theorem box26397_14_gram91_left_eq : splitChild? row26397Orientation.signs box26397_14_gram90_left 0 0 2 4 (-67019078529360) false = box26397_14_gram91_left := by decide +kernel

private def box26397_14_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram90_left 0 0 2 4 (-67019078529360) true).map Grid.toRows)
private def box26397_14_gram91_right : Option (Grid 12) := box26397_14_gram91_rightRows.map Grid.ofRows
private theorem box26397_14_gram91_right_eq : splitChild? row26397Orientation.signs box26397_14_gram90_left 0 0 2 4 (-67019078529360) true = box26397_14_gram91_right := by decide +kernel

private theorem box26397_14_gram92_run : box26397_14_gram91_left.bind (run row26397Orientation.signs 0 0x0) = box26397_14_gram91_left :=
  run_from_zero row26397Orientation.signs 0 box26397_14_gram91_left

private def box26397_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram91_left 0 0 4 7 (-96485009565134) false).map Grid.toRows)
private def box26397_14_gram92_left : Option (Grid 12) := box26397_14_gram92_leftRows.map Grid.ofRows
private theorem box26397_14_gram92_left_eq : splitChild? row26397Orientation.signs box26397_14_gram91_left 0 0 4 7 (-96485009565134) false = box26397_14_gram92_left := by decide +kernel

private def box26397_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram91_left 0 0 4 7 (-96485009565134) true).map Grid.toRows)
private def box26397_14_gram92_right : Option (Grid 12) := box26397_14_gram92_rightRows.map Grid.ofRows
private theorem box26397_14_gram92_right_eq : splitChild? row26397Orientation.signs box26397_14_gram91_left 0 0 4 7 (-96485009565134) true = box26397_14_gram92_right := by decide +kernel

private def box26397_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram92_left.bind (run row26397Orientation.signs 2 0xa7849274))).map Grid.toRows)
private def box26397_14_gram93_run0 : Option (Grid 12) := box26397_14_gram93_run0Rows.map Grid.ofRows
private theorem box26397_14_gram93_run0_eq : (box26397_14_gram92_left.bind (run row26397Orientation.signs 2 0xa7849274)) = box26397_14_gram93_run0 := by decide +kernel

private theorem box26397_14_gram93_run : box26397_14_gram92_left.bind (run row26397Orientation.signs 2 0xa7849274) = box26397_14_gram93_run0 :=
  box26397_14_gram93_run0_eq

private def box26397_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram93_run0 0 0 2 4 (-86139436664685) false).map Grid.toRows)
private def box26397_14_gram93_left : Option (Grid 12) := box26397_14_gram93_leftRows.map Grid.ofRows
private theorem box26397_14_gram93_left_eq : splitChild? row26397Orientation.signs box26397_14_gram93_run0 0 0 2 4 (-86139436664685) false = box26397_14_gram93_left := by decide +kernel

private def box26397_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram93_run0 0 0 2 4 (-86139436664685) true).map Grid.toRows)
private def box26397_14_gram93_right : Option (Grid 12) := box26397_14_gram93_rightRows.map Grid.ofRows
private theorem box26397_14_gram93_right_eq : splitChild? row26397Orientation.signs box26397_14_gram93_run0 0 0 2 4 (-86139436664685) true = box26397_14_gram93_right := by decide +kernel

private def box26397_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram93_left.bind (run row26397Orientation.signs 32 0xba97b9a5b1a5a784a293a4b8ba97b9a5a7843210a4b8ba97b9a5a784953284328271213071203210a4b8ba97b9a5a78495328432a13271328271213071203210a4b8ba97b9a5a78421303210a4b8ba97b9a5b974a2935293a2539532843271328271b460213071203210ba97b9a5b084b974a29352939532843271328271b460213071203210ba97b9a5b084b974ba7380739532b46021303210b387736452938432b0618231b96063403240614021403210b076219491646042b4718471714061407130732063106072b9627042709496749274736476429042))).map Grid.toRows)
private def box26397_14_gram94_run0 : Option (Grid 12) := box26397_14_gram94_run0Rows.map Grid.ofRows
private theorem box26397_14_gram94_run0_eq : (box26397_14_gram93_left.bind (run row26397Orientation.signs 32 0xba97b9a5b1a5a784a293a4b8ba97b9a5a7843210a4b8ba97b9a5a784953284328271213071203210a4b8ba97b9a5a78495328432a13271328271213071203210a4b8ba97b9a5a78421303210a4b8ba97b9a5b974a2935293a2539532843271328271b460213071203210ba97b9a5b084b974a29352939532843271328271b460213071203210ba97b9a5b084b974ba7380739532b46021303210b387736452938432b0618231b96063403240614021403210b076219491646042b4718471714061407130732063106072b9627042709496749274736476429042)) = box26397_14_gram94_run0 := by decide +kernel

private def box26397_14_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram94_run0.bind (run row26397Orientation.signs 32 0xba97b9a5b1a5a784a293a4b8ba97b9a5a7843210a4b8ba97b9a5a784953284328271213071203210a4b8ba97b9a5a78495328432a13271328271213071203210a4b8ba97b9a5a78421303210a4b8ba97b9a5b974a2935293a2539532843271328271b460213071203210ba97b9a5b084b974a29352939532843271328271b460213071203210ba97b9a5b084b974ba7380739532b46021303210))).map Grid.toRows)
private def box26397_14_gram94_run32 : Option (Grid 12) := box26397_14_gram94_run32Rows.map Grid.ofRows
private theorem box26397_14_gram94_run32_eq : (box26397_14_gram94_run0.bind (run row26397Orientation.signs 32 0xba97b9a5b1a5a784a293a4b8ba97b9a5a7843210a4b8ba97b9a5a784953284328271213071203210a4b8ba97b9a5a78495328432a13271328271213071203210a4b8ba97b9a5a78421303210a4b8ba97b9a5b974a2935293a2539532843271328271b460213071203210ba97b9a5b084b974a29352939532843271328271b460213071203210ba97b9a5b084b974ba7380739532b46021303210)) = box26397_14_gram94_run32 := by decide +kernel

private def box26397_14_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram94_run32.bind (run row26397Orientation.signs 32 0xba97b9a5b1a5a784a293a4b8ba97b9a5a7843210a4b8ba97b9a5a784953284328271213071203210a4b8ba97b9a5a78495328432a13271328271213071203210a4b8ba97b9a5a78421303210a4b8ba97b9a5b974a2935293a253))).map Grid.toRows)
private def box26397_14_gram94_run64 : Option (Grid 12) := box26397_14_gram94_run64Rows.map Grid.ofRows
private theorem box26397_14_gram94_run64_eq : (box26397_14_gram94_run32.bind (run row26397Orientation.signs 32 0xba97b9a5b1a5a784a293a4b8ba97b9a5a7843210a4b8ba97b9a5a784953284328271213071203210a4b8ba97b9a5a78495328432a13271328271213071203210a4b8ba97b9a5a78421303210a4b8ba97b9a5b974a2935293a253)) = box26397_14_gram94_run64 := by decide +kernel

private def box26397_14_gram94_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram94_run64.bind (run row26397Orientation.signs 13 0xba97b9a5b1a5a784a293a4b8ba97b9a5a7843210a4b8ba97b9a5))).map Grid.toRows)
private def box26397_14_gram94_run96 : Option (Grid 12) := box26397_14_gram94_run96Rows.map Grid.ofRows
private theorem box26397_14_gram94_run96_eq : (box26397_14_gram94_run64.bind (run row26397Orientation.signs 13 0xba97b9a5b1a5a784a293a4b8ba97b9a5a7843210a4b8ba97b9a5)) = box26397_14_gram94_run96 := by decide +kernel

private theorem box26397_14_gram94_run : box26397_14_gram93_left.bind (run row26397Orientation.signs 109 0xba97b9a5b1a5a784a293a4b8ba97b9a5a7843210a4b8ba97b9a5a784953284328271213071203210a4b8ba97b9a5a78495328432a13271328271213071203210a4b8ba97b9a5a78421303210a4b8ba97b9a5b974a2935293a2539532843271328271b460213071203210ba97b9a5b084b974a29352939532843271328271b460213071203210ba97b9a5b084b974ba7380739532b46021303210b387736452938432b0618231b96063403240614021403210b076219491646042b4718471714061407130732063106072b9627042709496749274736476429042) = box26397_14_gram94_run96 :=
  run_from_eq row26397Orientation.signs 32 77 0xba97b9a5b1a5a784a293a4b8ba97b9a5a7843210a4b8ba97b9a5a784953284328271213071203210a4b8ba97b9a5a78495328432a13271328271213071203210a4b8ba97b9a5a78421303210a4b8ba97b9a5b974a2935293a2539532843271328271b460213071203210ba97b9a5b084b974a29352939532843271328271b460213071203210ba97b9a5b084b974ba7380739532b46021303210b387736452938432b0618231b96063403240614021403210b076219491646042b4718471714061407130732063106072b9627042709496749274736476429042 box26397_14_gram94_run0_eq (run_from_eq row26397Orientation.signs 32 45 0xba97b9a5b1a5a784a293a4b8ba97b9a5a7843210a4b8ba97b9a5a784953284328271213071203210a4b8ba97b9a5a78495328432a13271328271213071203210a4b8ba97b9a5a78421303210a4b8ba97b9a5b974a2935293a2539532843271328271b460213071203210ba97b9a5b084b974a29352939532843271328271b460213071203210ba97b9a5b084b974ba7380739532b46021303210 box26397_14_gram94_run32_eq (run_from_eq row26397Orientation.signs 32 13 0xba97b9a5b1a5a784a293a4b8ba97b9a5a7843210a4b8ba97b9a5a784953284328271213071203210a4b8ba97b9a5a78495328432a13271328271213071203210a4b8ba97b9a5a78421303210a4b8ba97b9a5b974a2935293a253 box26397_14_gram94_run64_eq (box26397_14_gram94_run96_eq)))

private def box26397_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram94_run96 0 0 4 7 (-107769450782871) false).map Grid.toRows)
private def box26397_14_gram94_left : Option (Grid 12) := box26397_14_gram94_leftRows.map Grid.ofRows
private theorem box26397_14_gram94_left_eq : splitChild? row26397Orientation.signs box26397_14_gram94_run96 0 0 4 7 (-107769450782871) false = box26397_14_gram94_left := by decide +kernel

private def box26397_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram94_run96 0 0 4 7 (-107769450782871) true).map Grid.toRows)
private def box26397_14_gram94_right : Option (Grid 12) := box26397_14_gram94_rightRows.map Grid.ofRows
private theorem box26397_14_gram94_right_eq : splitChild? row26397Orientation.signs box26397_14_gram94_run96 0 0 4 7 (-107769450782871) true = box26397_14_gram94_right := by decide +kernel

private def box26397_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram94_left.bind (run row26397Orientation.signs 32 0x74a9a4b7ba97b476a794a784a4b8b7a8ba97a497b476a794a784a4b8b7a8ba97a497a794a7848432a4b8b7a8b497a497b9a5a794a78482739532a4b8ba97a497a784b974927473647642))).map Grid.toRows)
private def box26397_14_gram95_run0 : Option (Grid 12) := box26397_14_gram95_run0Rows.map Grid.ofRows
private theorem box26397_14_gram95_run0_eq : (box26397_14_gram94_left.bind (run row26397Orientation.signs 32 0x74a9a4b7ba97b476a794a784a4b8b7a8ba97a497b476a794a784a4b8b7a8ba97a497a794a7848432a4b8b7a8b497a497b9a5a794a78482739532a4b8ba97a497a784b974927473647642)) = box26397_14_gram95_run0 := by decide +kernel

private def box26397_14_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram95_run0.bind (run row26397Orientation.signs 5 0x74a9a4b7ba97b476a794))).map Grid.toRows)
private def box26397_14_gram95_run32 : Option (Grid 12) := box26397_14_gram95_run32Rows.map Grid.ofRows
private theorem box26397_14_gram95_run32_eq : (box26397_14_gram95_run0.bind (run row26397Orientation.signs 5 0x74a9a4b7ba97b476a794)) = box26397_14_gram95_run32 := by decide +kernel

private theorem box26397_14_gram95_run : box26397_14_gram94_left.bind (run row26397Orientation.signs 37 0x74a9a4b7ba97b476a794a784a4b8b7a8ba97a497b476a794a784a4b8b7a8ba97a497a794a7848432a4b8b7a8b497a497b9a5a794a78482739532a4b8ba97a497a784b974927473647642) = box26397_14_gram95_run32 :=
  run_from_eq row26397Orientation.signs 32 5 0x74a9a4b7ba97b476a794a784a4b8b7a8ba97a497b476a794a784a4b8b7a8ba97a497a794a7848432a4b8b7a8b497a497b9a5a794a78482739532a4b8ba97a497a784b974927473647642 box26397_14_gram95_run0_eq (box26397_14_gram95_run32_eq)

def box26397_14_gram95 : Tree 12 := .close 37 0x74a9a4b7ba97b476a794a784a4b8b7a8ba97a497b476a794a784a4b8b7a8ba97a497a794a7848432a4b8b7a8b497a497b9a5a794a78482739532a4b8ba97a497a784b974927473647642
private theorem box26397_14_gram95_checked : box26397_14_gram95.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram94_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram95_run (by decide +kernel)

private def box26397_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram94_right.bind (run row26397Orientation.signs 32 0xb7a4a794a764a6b0b4a0a490a4b8b497a0b6b476b076a6b5a065a09465b150b16571b061a6b0b9a0a69075a9a4b8b7a8ba97b497b476b1a5a065a794a194a094a784a04265b150b16571b061a690a49075a9a4b8b7a8ba97b497b476a1b5b9a5b1a5a065a794a7846593a0429532753265b150b1b061a690a49075a9a6b8a4b8b7a8ba97b497a1b5b9a5b1a5a794a7845293a043a04295328432a1328671a490b9609140a4b8ba97b497b9a5a7849174a29352938273a043a04290429532843271328271b061b960714071203210a4b8ba97b1a5b97496749274907473645293764270428432a1328271b06171402130))).map Grid.toRows)
private def box26397_14_gram96_run0 : Option (Grid 12) := box26397_14_gram96_run0Rows.map Grid.ofRows
private theorem box26397_14_gram96_run0_eq : (box26397_14_gram94_right.bind (run row26397Orientation.signs 32 0xb7a4a794a764a6b0b4a0a490a4b8b497a0b6b476b076a6b5a065a09465b150b16571b061a6b0b9a0a69075a9a4b8b7a8ba97b497b476b1a5a065a794a194a094a784a04265b150b16571b061a690a49075a9a4b8b7a8ba97b497b476a1b5b9a5b1a5a065a794a7846593a0429532753265b150b1b061a690a49075a9a6b8a4b8b7a8ba97b497a1b5b9a5b1a5a794a7845293a043a04295328432a1328671a490b9609140a4b8ba97b497b9a5a7849174a29352938273a043a04290429532843271328271b061b960714071203210a4b8ba97b1a5b97496749274907473645293764270428432a1328271b06171402130)) = box26397_14_gram96_run0 := by decide +kernel

private def box26397_14_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram96_run0.bind (run row26397Orientation.signs 32 0xb7a4a794a764a6b0b4a0a490a4b8b497a0b6b476b076a6b5a065a09465b150b16571b061a6b0b9a0a69075a9a4b8b7a8ba97b497b476b1a5a065a794a194a094a784a04265b150b16571b061a690a49075a9a4b8b7a8ba97b497b476a1b5b9a5b1a5a065a794a7846593a0429532753265b150b1b061a690a49075a9a6b8a4b8b7a8ba97b497a1b5b9a5b1a5a794a7845293a043a04295328432a1328671a490b9609140a4b8ba97b497b9a5a7849174))).map Grid.toRows)
private def box26397_14_gram96_run32 : Option (Grid 12) := box26397_14_gram96_run32Rows.map Grid.ofRows
private theorem box26397_14_gram96_run32_eq : (box26397_14_gram96_run0.bind (run row26397Orientation.signs 32 0xb7a4a794a764a6b0b4a0a490a4b8b497a0b6b476b076a6b5a065a09465b150b16571b061a6b0b9a0a69075a9a4b8b7a8ba97b497b476b1a5a065a794a194a094a784a04265b150b16571b061a690a49075a9a4b8b7a8ba97b497b476a1b5b9a5b1a5a065a794a7846593a0429532753265b150b1b061a690a49075a9a6b8a4b8b7a8ba97b497a1b5b9a5b1a5a794a7845293a043a04295328432a1328671a490b9609140a4b8ba97b497b9a5a7849174)) = box26397_14_gram96_run32 := by decide +kernel

private def box26397_14_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram96_run32.bind (run row26397Orientation.signs 32 0xb7a4a794a764a6b0b4a0a490a4b8b497a0b6b476b076a6b5a065a09465b150b16571b061a6b0b9a0a69075a9a4b8b7a8ba97b497b476b1a5a065a794a194a094a784a04265b150b16571b061a690a49075a9a4b8b7a8ba97b497b476a1b5b9a5b1a5a065a794a7846593a04295327532))).map Grid.toRows)
private def box26397_14_gram96_run64 : Option (Grid 12) := box26397_14_gram96_run64Rows.map Grid.ofRows
private theorem box26397_14_gram96_run64_eq : (box26397_14_gram96_run32.bind (run row26397Orientation.signs 32 0xb7a4a794a764a6b0b4a0a490a4b8b497a0b6b476b076a6b5a065a09465b150b16571b061a6b0b9a0a69075a9a4b8b7a8ba97b497b476b1a5a065a794a194a094a784a04265b150b16571b061a690a49075a9a4b8b7a8ba97b497b476a1b5b9a5b1a5a065a794a7846593a04295327532)) = box26397_14_gram96_run64 := by decide +kernel

private def box26397_14_gram96_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram96_run64.bind (run row26397Orientation.signs 24 0xb7a4a794a764a6b0b4a0a490a4b8b497a0b6b476b076a6b5a065a09465b150b16571b061a6b0b9a0a69075a9a4b8b7a8))).map Grid.toRows)
private def box26397_14_gram96_run96 : Option (Grid 12) := box26397_14_gram96_run96Rows.map Grid.ofRows
private theorem box26397_14_gram96_run96_eq : (box26397_14_gram96_run64.bind (run row26397Orientation.signs 24 0xb7a4a794a764a6b0b4a0a490a4b8b497a0b6b476b076a6b5a065a09465b150b16571b061a6b0b9a0a69075a9a4b8b7a8)) = box26397_14_gram96_run96 := by decide +kernel

private theorem box26397_14_gram96_run : box26397_14_gram94_right.bind (run row26397Orientation.signs 120 0xb7a4a794a764a6b0b4a0a490a4b8b497a0b6b476b076a6b5a065a09465b150b16571b061a6b0b9a0a69075a9a4b8b7a8ba97b497b476b1a5a065a794a194a094a784a04265b150b16571b061a690a49075a9a4b8b7a8ba97b497b476a1b5b9a5b1a5a065a794a7846593a0429532753265b150b1b061a690a49075a9a6b8a4b8b7a8ba97b497a1b5b9a5b1a5a794a7845293a043a04295328432a1328671a490b9609140a4b8ba97b497b9a5a7849174a29352938273a043a04290429532843271328271b061b960714071203210a4b8ba97b1a5b97496749274907473645293764270428432a1328271b06171402130) = box26397_14_gram96_run96 :=
  run_from_eq row26397Orientation.signs 32 88 0xb7a4a794a764a6b0b4a0a490a4b8b497a0b6b476b076a6b5a065a09465b150b16571b061a6b0b9a0a69075a9a4b8b7a8ba97b497b476b1a5a065a794a194a094a784a04265b150b16571b061a690a49075a9a4b8b7a8ba97b497b476a1b5b9a5b1a5a065a794a7846593a0429532753265b150b1b061a690a49075a9a6b8a4b8b7a8ba97b497a1b5b9a5b1a5a794a7845293a043a04295328432a1328671a490b9609140a4b8ba97b497b9a5a7849174a29352938273a043a04290429532843271328271b061b960714071203210a4b8ba97b1a5b97496749274907473645293764270428432a1328271b06171402130 box26397_14_gram96_run0_eq (run_from_eq row26397Orientation.signs 32 56 0xb7a4a794a764a6b0b4a0a490a4b8b497a0b6b476b076a6b5a065a09465b150b16571b061a6b0b9a0a69075a9a4b8b7a8ba97b497b476b1a5a065a794a194a094a784a04265b150b16571b061a690a49075a9a4b8b7a8ba97b497b476a1b5b9a5b1a5a065a794a7846593a0429532753265b150b1b061a690a49075a9a6b8a4b8b7a8ba97b497a1b5b9a5b1a5a794a7845293a043a04295328432a1328671a490b9609140a4b8ba97b497b9a5a7849174 box26397_14_gram96_run32_eq (run_from_eq row26397Orientation.signs 32 24 0xb7a4a794a764a6b0b4a0a490a4b8b497a0b6b476b076a6b5a065a09465b150b16571b061a6b0b9a0a69075a9a4b8b7a8ba97b497b476b1a5a065a794a194a094a784a04265b150b16571b061a690a49075a9a4b8b7a8ba97b497b476a1b5b9a5b1a5a065a794a7846593a04295327532 box26397_14_gram96_run64_eq (box26397_14_gram96_run96_eq)))

def box26397_14_gram96 : Tree 12 := .close 120 0xb7a4a794a764a6b0b4a0a490a4b8b497a0b6b476b076a6b5a065a09465b150b16571b061a6b0b9a0a69075a9a4b8b7a8ba97b497b476b1a5a065a794a194a094a784a04265b150b16571b061a690a49075a9a4b8b7a8ba97b497b476a1b5b9a5b1a5a065a794a7846593a0429532753265b150b1b061a690a49075a9a6b8a4b8b7a8ba97b497a1b5b9a5b1a5a794a7845293a043a04295328432a1328671a490b9609140a4b8ba97b497b9a5a7849174a29352938273a043a04290429532843271328271b061b960714071203210a4b8ba97b1a5b97496749274907473645293764270428432a1328271b06171402130
private theorem box26397_14_gram96_checked : box26397_14_gram96.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram94_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram96_run (by decide +kernel)

def box26397_14_gram94 : Tree 12 := .split 109 0xba97b9a5b1a5a784a293a4b8ba97b9a5a7843210a4b8ba97b9a5a784953284328271213071203210a4b8ba97b9a5a78495328432a13271328271213071203210a4b8ba97b9a5a78421303210a4b8ba97b9a5b974a2935293a2539532843271328271b460213071203210ba97b9a5b084b974a29352939532843271328271b460213071203210ba97b9a5b084b974ba7380739532b46021303210b387736452938432b0618231b96063403240614021403210b076219491646042b4718471714061407130732063106072b9627042709496749274736476429042 4 7 (-107769450782871) box26397_14_gram95 box26397_14_gram96
private theorem box26397_14_gram94_checked : box26397_14_gram94.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram93_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram94_run box26397_14_gram94_left_eq box26397_14_gram94_right_eq box26397_14_gram95_checked box26397_14_gram96_checked

private def box26397_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram93_right.bind (run row26397Orientation.signs 9 0x214021303240321021949164967492747642))).map Grid.toRows)
private def box26397_14_gram97_run0 : Option (Grid 12) := box26397_14_gram97_run0Rows.map Grid.ofRows
private theorem box26397_14_gram97_run0_eq : (box26397_14_gram93_right.bind (run row26397Orientation.signs 9 0x214021303240321021949164967492747642)) = box26397_14_gram97_run0 := by decide +kernel

private theorem box26397_14_gram97_run : box26397_14_gram93_right.bind (run row26397Orientation.signs 9 0x214021303240321021949164967492747642) = box26397_14_gram97_run0 :=
  box26397_14_gram97_run0_eq

def box26397_14_gram97 : Tree 12 := .close 9 0x214021303240321021949164967492747642
private theorem box26397_14_gram97_checked : box26397_14_gram97.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram93_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram97_run (by decide +kernel)

def box26397_14_gram93 : Tree 12 := .split 2 0xa7849274 2 4 (-86139436664685) box26397_14_gram94 box26397_14_gram97
private theorem box26397_14_gram93_checked : box26397_14_gram93.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram92_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram93_run box26397_14_gram93_left_eq box26397_14_gram93_right_eq box26397_14_gram94_checked box26397_14_gram97_checked

private def box26397_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram92_right.bind (run row26397Orientation.signs 4 0x9064967492747642))).map Grid.toRows)
private def box26397_14_gram98_run0 : Option (Grid 12) := box26397_14_gram98_run0Rows.map Grid.ofRows
private theorem box26397_14_gram98_run0_eq : (box26397_14_gram92_right.bind (run row26397Orientation.signs 4 0x9064967492747642)) = box26397_14_gram98_run0 := by decide +kernel

private theorem box26397_14_gram98_run : box26397_14_gram92_right.bind (run row26397Orientation.signs 4 0x9064967492747642) = box26397_14_gram98_run0 :=
  box26397_14_gram98_run0_eq

private def box26397_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram98_run0 0 0 2 4 (-86139436664685) false).map Grid.toRows)
private def box26397_14_gram98_left : Option (Grid 12) := box26397_14_gram98_leftRows.map Grid.ofRows
private theorem box26397_14_gram98_left_eq : splitChild? row26397Orientation.signs box26397_14_gram98_run0 0 0 2 4 (-86139436664685) false = box26397_14_gram98_left := by decide +kernel

private def box26397_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram98_run0 0 0 2 4 (-86139436664685) true).map Grid.toRows)
private def box26397_14_gram98_right : Option (Grid 12) := box26397_14_gram98_rightRows.map Grid.ofRows
private theorem box26397_14_gram98_right_eq : splitChild? row26397Orientation.signs box26397_14_gram98_run0 0 0 2 4 (-86139436664685) true = box26397_14_gram98_right := by decide +kernel

private def box26397_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram98_left.bind (run row26397Orientation.signs 1 0x2140))).map Grid.toRows)
private def box26397_14_gram99_run0 : Option (Grid 12) := box26397_14_gram99_run0Rows.map Grid.ofRows
private theorem box26397_14_gram99_run0_eq : (box26397_14_gram98_left.bind (run row26397Orientation.signs 1 0x2140)) = box26397_14_gram99_run0 := by decide +kernel

private theorem box26397_14_gram99_run : box26397_14_gram98_left.bind (run row26397Orientation.signs 1 0x2140) = box26397_14_gram99_run0 :=
  box26397_14_gram99_run0_eq

private def box26397_14_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram99_run0 0 0 4 7 (-85200568347397) false).map Grid.toRows)
private def box26397_14_gram99_left : Option (Grid 12) := box26397_14_gram99_leftRows.map Grid.ofRows
private theorem box26397_14_gram99_left_eq : splitChild? row26397Orientation.signs box26397_14_gram99_run0 0 0 4 7 (-85200568347397) false = box26397_14_gram99_left := by decide +kernel

private def box26397_14_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram99_run0 0 0 4 7 (-85200568347397) true).map Grid.toRows)
private def box26397_14_gram99_right : Option (Grid 12) := box26397_14_gram99_rightRows.map Grid.ofRows
private theorem box26397_14_gram99_right_eq : splitChild? row26397Orientation.signs box26397_14_gram99_run0 0 0 4 7 (-85200568347397) true = box26397_14_gram99_right := by decide +kernel

private def box26397_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram99_left.bind (run row26397Orientation.signs 32 0xb094b064607276b1b9a0b4a0a490b7a8ba97b476b1a5a065a794a194a094a784b07465b150b16571b061a690a490b960a6b8a4b8b7a8ba97b497b476a1b5b1a5a794a194a094a7849174b07475a3a043a4907120a4b8b9a8b7a8ba97a187a794a7849874a043a042753284327132a490b960213071203210a4b8b9a8ba97b0849874a29352938273804384328671b960213071203210b9a8ba7498748273a0429832a4328432827121303210b0747364a29396406340324091407140614021403210b476219490749164704260427581b47184717160614071949164706460929042a2976394a784967492747642))).map Grid.toRows)
private def box26397_14_gram100_run0 : Option (Grid 12) := box26397_14_gram100_run0Rows.map Grid.ofRows
private theorem box26397_14_gram100_run0_eq : (box26397_14_gram99_left.bind (run row26397Orientation.signs 32 0xb094b064607276b1b9a0b4a0a490b7a8ba97b476b1a5a065a794a194a094a784b07465b150b16571b061a690a490b960a6b8a4b8b7a8ba97b497b476a1b5b1a5a794a194a094a7849174b07475a3a043a4907120a4b8b9a8b7a8ba97a187a794a7849874a043a042753284327132a490b960213071203210a4b8b9a8ba97b0849874a29352938273804384328671b960213071203210b9a8ba7498748273a0429832a4328432827121303210b0747364a29396406340324091407140614021403210b476219490749164704260427581b47184717160614071949164706460929042a2976394a784967492747642)) = box26397_14_gram100_run0 := by decide +kernel

private def box26397_14_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram100_run0.bind (run row26397Orientation.signs 32 0xb094b064607276b1b9a0b4a0a490b7a8ba97b476b1a5a065a794a194a094a784b07465b150b16571b061a690a490b960a6b8a4b8b7a8ba97b497b476a1b5b1a5a794a194a094a7849174b07475a3a043a4907120a4b8b9a8b7a8ba97a187a794a7849874a043a042753284327132a490b960213071203210a4b8b9a8ba97b0849874a29352938273804384328671b960213071203210b9a8ba7498748273a0429832a4328432827121303210b074))).map Grid.toRows)
private def box26397_14_gram100_run32 : Option (Grid 12) := box26397_14_gram100_run32Rows.map Grid.ofRows
private theorem box26397_14_gram100_run32_eq : (box26397_14_gram100_run0.bind (run row26397Orientation.signs 32 0xb094b064607276b1b9a0b4a0a490b7a8ba97b476b1a5a065a794a194a094a784b07465b150b16571b061a690a490b960a6b8a4b8b7a8ba97b497b476a1b5b1a5a794a194a094a7849174b07475a3a043a4907120a4b8b9a8b7a8ba97a187a794a7849874a043a042753284327132a490b960213071203210a4b8b9a8ba97b0849874a29352938273804384328671b960213071203210b9a8ba7498748273a0429832a4328432827121303210b074)) = box26397_14_gram100_run32 := by decide +kernel

private def box26397_14_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram100_run32.bind (run row26397Orientation.signs 32 0xb094b064607276b1b9a0b4a0a490b7a8ba97b476b1a5a065a794a194a094a784b07465b150b16571b061a690a490b960a6b8a4b8b7a8ba97b497b476a1b5b1a5a794a194a094a7849174b07475a3a043a4907120a4b8b9a8b7a8ba97a187a794a7849874a043a042753284327132))).map Grid.toRows)
private def box26397_14_gram100_run64 : Option (Grid 12) := box26397_14_gram100_run64Rows.map Grid.ofRows
private theorem box26397_14_gram100_run64_eq : (box26397_14_gram100_run32.bind (run row26397Orientation.signs 32 0xb094b064607276b1b9a0b4a0a490b7a8ba97b476b1a5a065a794a194a094a784b07465b150b16571b061a690a490b960a6b8a4b8b7a8ba97b497b476a1b5b1a5a794a194a094a7849174b07475a3a043a4907120a4b8b9a8b7a8ba97a187a794a7849874a043a042753284327132)) = box26397_14_gram100_run64 := by decide +kernel

private def box26397_14_gram100_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram100_run64.bind (run row26397Orientation.signs 23 0xb094b064607276b1b9a0b4a0a490b7a8ba97b476b1a5a065a794a194a094a784b07465b150b16571b061a690a490))).map Grid.toRows)
private def box26397_14_gram100_run96 : Option (Grid 12) := box26397_14_gram100_run96Rows.map Grid.ofRows
private theorem box26397_14_gram100_run96_eq : (box26397_14_gram100_run64.bind (run row26397Orientation.signs 23 0xb094b064607276b1b9a0b4a0a490b7a8ba97b476b1a5a065a794a194a094a784b07465b150b16571b061a690a490)) = box26397_14_gram100_run96 := by decide +kernel

private theorem box26397_14_gram100_run : box26397_14_gram99_left.bind (run row26397Orientation.signs 119 0xb094b064607276b1b9a0b4a0a490b7a8ba97b476b1a5a065a794a194a094a784b07465b150b16571b061a690a490b960a6b8a4b8b7a8ba97b497b476a1b5b1a5a794a194a094a7849174b07475a3a043a4907120a4b8b9a8b7a8ba97a187a794a7849874a043a042753284327132a490b960213071203210a4b8b9a8ba97b0849874a29352938273804384328671b960213071203210b9a8ba7498748273a0429832a4328432827121303210b0747364a29396406340324091407140614021403210b476219490749164704260427581b47184717160614071949164706460929042a2976394a784967492747642) = box26397_14_gram100_run96 :=
  run_from_eq row26397Orientation.signs 32 87 0xb094b064607276b1b9a0b4a0a490b7a8ba97b476b1a5a065a794a194a094a784b07465b150b16571b061a690a490b960a6b8a4b8b7a8ba97b497b476a1b5b1a5a794a194a094a7849174b07475a3a043a4907120a4b8b9a8b7a8ba97a187a794a7849874a043a042753284327132a490b960213071203210a4b8b9a8ba97b0849874a29352938273804384328671b960213071203210b9a8ba7498748273a0429832a4328432827121303210b0747364a29396406340324091407140614021403210b476219490749164704260427581b47184717160614071949164706460929042a2976394a784967492747642 box26397_14_gram100_run0_eq (run_from_eq row26397Orientation.signs 32 55 0xb094b064607276b1b9a0b4a0a490b7a8ba97b476b1a5a065a794a194a094a784b07465b150b16571b061a690a490b960a6b8a4b8b7a8ba97b497b476a1b5b1a5a794a194a094a7849174b07475a3a043a4907120a4b8b9a8b7a8ba97a187a794a7849874a043a042753284327132a490b960213071203210a4b8b9a8ba97b0849874a29352938273804384328671b960213071203210b9a8ba7498748273a0429832a4328432827121303210b074 box26397_14_gram100_run32_eq (run_from_eq row26397Orientation.signs 32 23 0xb094b064607276b1b9a0b4a0a490b7a8ba97b476b1a5a065a794a194a094a784b07465b150b16571b061a690a490b960a6b8a4b8b7a8ba97b497b476a1b5b1a5a794a194a094a7849174b07475a3a043a4907120a4b8b9a8b7a8ba97a187a794a7849874a043a042753284327132 box26397_14_gram100_run64_eq (box26397_14_gram100_run96_eq)))

def box26397_14_gram100 : Tree 12 := .close 119 0xb094b064607276b1b9a0b4a0a490b7a8ba97b476b1a5a065a794a194a094a784b07465b150b16571b061a690a490b960a6b8a4b8b7a8ba97b497b476a1b5b1a5a794a194a094a7849174b07475a3a043a4907120a4b8b9a8b7a8ba97a187a794a7849874a043a042753284327132a490b960213071203210a4b8b9a8ba97b0849874a29352938273804384328671b960213071203210b9a8ba7498748273a0429832a4328432827121303210b0747364a29396406340324091407140614021403210b476219490749164704260427581b47184717160614071949164706460929042a2976394a784967492747642
private theorem box26397_14_gram100_checked : box26397_14_gram100.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram99_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram100_run (by decide +kernel)

private def box26397_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram99_right.bind (run row26397Orientation.signs 8 0x72407042706460929042609496749274))).map Grid.toRows)
private def box26397_14_gram101_run0 : Option (Grid 12) := box26397_14_gram101_run0Rows.map Grid.ofRows
private theorem box26397_14_gram101_run0_eq : (box26397_14_gram99_right.bind (run row26397Orientation.signs 8 0x72407042706460929042609496749274)) = box26397_14_gram101_run0 := by decide +kernel

private theorem box26397_14_gram101_run : box26397_14_gram99_right.bind (run row26397Orientation.signs 8 0x72407042706460929042609496749274) = box26397_14_gram101_run0 :=
  box26397_14_gram101_run0_eq

def box26397_14_gram101 : Tree 12 := .close 8 0x72407042706460929042609496749274
private theorem box26397_14_gram101_checked : box26397_14_gram101.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram99_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram101_run (by decide +kernel)

def box26397_14_gram99 : Tree 12 := .split 1 0x2140 4 7 (-85200568347397) box26397_14_gram100 box26397_14_gram101
private theorem box26397_14_gram99_checked : box26397_14_gram99.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram98_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram99_run box26397_14_gram99_left_eq box26397_14_gram99_right_eq box26397_14_gram100_checked box26397_14_gram101_checked

private def box26397_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram98_right.bind (run row26397Orientation.signs 16 0x2074704274207094706460929072764290427420709660949674927476429042))).map Grid.toRows)
private def box26397_14_gram102_run0 : Option (Grid 12) := box26397_14_gram102_run0Rows.map Grid.ofRows
private theorem box26397_14_gram102_run0_eq : (box26397_14_gram98_right.bind (run row26397Orientation.signs 16 0x2074704274207094706460929072764290427420709660949674927476429042)) = box26397_14_gram102_run0 := by decide +kernel

private theorem box26397_14_gram102_run : box26397_14_gram98_right.bind (run row26397Orientation.signs 16 0x2074704274207094706460929072764290427420709660949674927476429042) = box26397_14_gram102_run0 :=
  box26397_14_gram102_run0_eq

def box26397_14_gram102 : Tree 12 := .close 16 0x2074704274207094706460929072764290427420709660949674927476429042
private theorem box26397_14_gram102_checked : box26397_14_gram102.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram98_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram102_run (by decide +kernel)

def box26397_14_gram98 : Tree 12 := .split 4 0x9064967492747642 2 4 (-86139436664685) box26397_14_gram99 box26397_14_gram102
private theorem box26397_14_gram98_checked : box26397_14_gram98.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram92_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram98_run box26397_14_gram98_left_eq box26397_14_gram98_right_eq box26397_14_gram99_checked box26397_14_gram102_checked

def box26397_14_gram92 : Tree 12 := .split 0 0x0 4 7 (-96485009565134) box26397_14_gram93 box26397_14_gram98
private theorem box26397_14_gram92_checked : box26397_14_gram92.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram91_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram92_run box26397_14_gram92_left_eq box26397_14_gram92_right_eq box26397_14_gram93_checked box26397_14_gram98_checked

private def box26397_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram91_right.bind (run row26397Orientation.signs 4 0x3210216076426042))).map Grid.toRows)
private def box26397_14_gram103_run0 : Option (Grid 12) := box26397_14_gram103_run0Rows.map Grid.ofRows
private theorem box26397_14_gram103_run0_eq : (box26397_14_gram91_right.bind (run row26397Orientation.signs 4 0x3210216076426042)) = box26397_14_gram103_run0 := by decide +kernel

private theorem box26397_14_gram103_run : box26397_14_gram91_right.bind (run row26397Orientation.signs 4 0x3210216076426042) = box26397_14_gram103_run0 :=
  box26397_14_gram103_run0_eq

private def box26397_14_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram103_run0 0 0 4 7 (-96485009565134) false).map Grid.toRows)
private def box26397_14_gram103_left : Option (Grid 12) := box26397_14_gram103_leftRows.map Grid.ofRows
private theorem box26397_14_gram103_left_eq : splitChild? row26397Orientation.signs box26397_14_gram103_run0 0 0 4 7 (-96485009565134) false = box26397_14_gram103_left := by decide +kernel

private def box26397_14_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram103_run0 0 0 4 7 (-96485009565134) true).map Grid.toRows)
private def box26397_14_gram103_right : Option (Grid 12) := box26397_14_gram103_rightRows.map Grid.ofRows
private theorem box26397_14_gram103_right_eq : splitChild? row26397Orientation.signs box26397_14_gram103_run0 0 0 4 7 (-96485009565134) true = box26397_14_gram103_right := by decide +kernel

private def box26397_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram103_left.bind (run row26397Orientation.signs 11 0x70627642704274207094906290429674927470627642))).map Grid.toRows)
private def box26397_14_gram104_run0 : Option (Grid 12) := box26397_14_gram104_run0Rows.map Grid.ofRows
private theorem box26397_14_gram104_run0_eq : (box26397_14_gram103_left.bind (run row26397Orientation.signs 11 0x70627642704274207094906290429674927470627642)) = box26397_14_gram104_run0 := by decide +kernel

private theorem box26397_14_gram104_run : box26397_14_gram103_left.bind (run row26397Orientation.signs 11 0x70627642704274207094906290429674927470627642) = box26397_14_gram104_run0 :=
  box26397_14_gram104_run0_eq

def box26397_14_gram104 : Tree 12 := .close 11 0x70627642704274207094906290429674927470627642
private theorem box26397_14_gram104_checked : box26397_14_gram104.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram103_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram104_run (by decide +kernel)

private def box26397_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram103_right.bind (run row26397Orientation.signs 8 0x31202143324032909062904296749274))).map Grid.toRows)
private def box26397_14_gram105_run0 : Option (Grid 12) := box26397_14_gram105_run0Rows.map Grid.ofRows
private theorem box26397_14_gram105_run0_eq : (box26397_14_gram103_right.bind (run row26397Orientation.signs 8 0x31202143324032909062904296749274)) = box26397_14_gram105_run0 := by decide +kernel

private theorem box26397_14_gram105_run : box26397_14_gram103_right.bind (run row26397Orientation.signs 8 0x31202143324032909062904296749274) = box26397_14_gram105_run0 :=
  box26397_14_gram105_run0_eq

def box26397_14_gram105 : Tree 12 := .close 8 0x31202143324032909062904296749274
private theorem box26397_14_gram105_checked : box26397_14_gram105.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram103_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram105_run (by decide +kernel)

def box26397_14_gram103 : Tree 12 := .split 4 0x3210216076426042 4 7 (-96485009565134) box26397_14_gram104 box26397_14_gram105
private theorem box26397_14_gram103_checked : box26397_14_gram103.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram91_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram103_run box26397_14_gram103_left_eq box26397_14_gram103_right_eq box26397_14_gram104_checked box26397_14_gram105_checked

def box26397_14_gram91 : Tree 12 := .split 0 0x0 2 4 (-67019078529360) box26397_14_gram92 box26397_14_gram103
private theorem box26397_14_gram91_checked : box26397_14_gram91.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram90_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram91_run box26397_14_gram91_left_eq box26397_14_gram91_right_eq box26397_14_gram92_checked box26397_14_gram103_checked

private theorem box26397_14_gram106_run : box26397_14_gram90_right.bind (run row26397Orientation.signs 0 0x0) = box26397_14_gram90_right :=
  run_from_zero row26397Orientation.signs 0 box26397_14_gram90_right

private def box26397_14_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram90_right 0 0 2 4 (-67019078529360) false).map Grid.toRows)
private def box26397_14_gram106_left : Option (Grid 12) := box26397_14_gram106_leftRows.map Grid.ofRows
private theorem box26397_14_gram106_left_eq : splitChild? row26397Orientation.signs box26397_14_gram90_right 0 0 2 4 (-67019078529360) false = box26397_14_gram106_left := by decide +kernel

private def box26397_14_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram90_right 0 0 2 4 (-67019078529360) true).map Grid.toRows)
private def box26397_14_gram106_right : Option (Grid 12) := box26397_14_gram106_rightRows.map Grid.ofRows
private theorem box26397_14_gram106_right_eq : splitChild? row26397Orientation.signs box26397_14_gram90_right 0 0 2 4 (-67019078529360) true = box26397_14_gram106_right := by decide +kernel

private theorem box26397_14_gram107_run : box26397_14_gram106_left.bind (run row26397Orientation.signs 0 0x0) = box26397_14_gram106_left :=
  run_from_zero row26397Orientation.signs 0 box26397_14_gram106_left

private def box26397_14_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram106_left 0 0 4 7 (-51347244694185) false).map Grid.toRows)
private def box26397_14_gram107_left : Option (Grid 12) := box26397_14_gram107_leftRows.map Grid.ofRows
private theorem box26397_14_gram107_left_eq : splitChild? row26397Orientation.signs box26397_14_gram106_left 0 0 4 7 (-51347244694185) false = box26397_14_gram107_left := by decide +kernel

private def box26397_14_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram106_left 0 0 4 7 (-51347244694185) true).map Grid.toRows)
private def box26397_14_gram107_right : Option (Grid 12) := box26397_14_gram107_rightRows.map Grid.ofRows
private theorem box26397_14_gram107_right_eq : splitChild? row26397Orientation.signs box26397_14_gram106_left 0 0 4 7 (-51347244694185) true = box26397_14_gram107_right := by decide +kernel

private def box26397_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram107_left.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_14_gram108_run0 : Option (Grid 12) := box26397_14_gram108_run0Rows.map Grid.ofRows
private theorem box26397_14_gram108_run0_eq : (box26397_14_gram107_left.bind (run row26397Orientation.signs 1 0x9274)) = box26397_14_gram108_run0 := by decide +kernel

private theorem box26397_14_gram108_run : box26397_14_gram107_left.bind (run row26397Orientation.signs 1 0x9274) = box26397_14_gram108_run0 :=
  box26397_14_gram108_run0_eq

private def box26397_14_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram108_run0 0 0 2 4 (-86139436664685) false).map Grid.toRows)
private def box26397_14_gram108_left : Option (Grid 12) := box26397_14_gram108_leftRows.map Grid.ofRows
private theorem box26397_14_gram108_left_eq : splitChild? row26397Orientation.signs box26397_14_gram108_run0 0 0 2 4 (-86139436664685) false = box26397_14_gram108_left := by decide +kernel

private def box26397_14_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram108_run0 0 0 2 4 (-86139436664685) true).map Grid.toRows)
private def box26397_14_gram108_right : Option (Grid 12) := box26397_14_gram108_rightRows.map Grid.ofRows
private theorem box26397_14_gram108_right_eq : splitChild? row26397Orientation.signs box26397_14_gram108_run0 0 0 2 4 (-86139436664685) true = box26397_14_gram108_right := by decide +kernel

private theorem box26397_14_gram109_run : box26397_14_gram108_left.bind (run row26397Orientation.signs 0 0x0) = box26397_14_gram108_left :=
  run_from_zero row26397Orientation.signs 0 box26397_14_gram108_left

private def box26397_14_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram108_left 0 0 4 7 (-62631685911922) false).map Grid.toRows)
private def box26397_14_gram109_left : Option (Grid 12) := box26397_14_gram109_leftRows.map Grid.ofRows
private theorem box26397_14_gram109_left_eq : splitChild? row26397Orientation.signs box26397_14_gram108_left 0 0 4 7 (-62631685911922) false = box26397_14_gram109_left := by decide +kernel

private def box26397_14_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram108_left 0 0 4 7 (-62631685911922) true).map Grid.toRows)
private def box26397_14_gram109_right : Option (Grid 12) := box26397_14_gram109_rightRows.map Grid.ofRows
private theorem box26397_14_gram109_right_eq : splitChild? row26397Orientation.signs box26397_14_gram108_left 0 0 4 7 (-62631685911922) true = box26397_14_gram109_right := by decide +kernel

private def box26397_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram109_left.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_14_gram110_run0 : Option (Grid 12) := box26397_14_gram110_run0Rows.map Grid.ofRows
private theorem box26397_14_gram110_run0_eq : (box26397_14_gram109_left.bind (run row26397Orientation.signs 1 0x9274)) = box26397_14_gram110_run0 := by decide +kernel

private theorem box26397_14_gram110_run : box26397_14_gram109_left.bind (run row26397Orientation.signs 1 0x9274) = box26397_14_gram110_run0 :=
  box26397_14_gram110_run0_eq

private def box26397_14_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram110_run0 0 0 2 4 (-95699615732347) false).map Grid.toRows)
private def box26397_14_gram110_left : Option (Grid 12) := box26397_14_gram110_leftRows.map Grid.ofRows
private theorem box26397_14_gram110_left_eq : splitChild? row26397Orientation.signs box26397_14_gram110_run0 0 0 2 4 (-95699615732347) false = box26397_14_gram110_left := by decide +kernel

private def box26397_14_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram110_run0 0 0 2 4 (-95699615732347) true).map Grid.toRows)
private def box26397_14_gram110_right : Option (Grid 12) := box26397_14_gram110_rightRows.map Grid.ofRows
private theorem box26397_14_gram110_right_eq : splitChild? row26397Orientation.signs box26397_14_gram110_run0 0 0 2 4 (-95699615732347) true = box26397_14_gram110_right := by decide +kernel

private def box26397_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram110_left.bind (run row26397Orientation.signs 3 0x907490727042))).map Grid.toRows)
private def box26397_14_gram111_run0 : Option (Grid 12) := box26397_14_gram111_run0Rows.map Grid.ofRows
private theorem box26397_14_gram111_run0_eq : (box26397_14_gram110_left.bind (run row26397Orientation.signs 3 0x907490727042)) = box26397_14_gram111_run0 := by decide +kernel

private theorem box26397_14_gram111_run : box26397_14_gram110_left.bind (run row26397Orientation.signs 3 0x907490727042) = box26397_14_gram111_run0 :=
  box26397_14_gram111_run0_eq

def box26397_14_gram111 : Tree 12 := .close 3 0x907490727042
private theorem box26397_14_gram111_checked : box26397_14_gram111.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram110_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram111_run (by decide +kernel)

private def box26397_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram110_right.bind (run row26397Orientation.signs 3 0x907290427042))).map Grid.toRows)
private def box26397_14_gram112_run0 : Option (Grid 12) := box26397_14_gram112_run0Rows.map Grid.ofRows
private theorem box26397_14_gram112_run0_eq : (box26397_14_gram110_right.bind (run row26397Orientation.signs 3 0x907290427042)) = box26397_14_gram112_run0 := by decide +kernel

private theorem box26397_14_gram112_run : box26397_14_gram110_right.bind (run row26397Orientation.signs 3 0x907290427042) = box26397_14_gram112_run0 :=
  box26397_14_gram112_run0_eq

def box26397_14_gram112 : Tree 12 := .close 3 0x907290427042
private theorem box26397_14_gram112_checked : box26397_14_gram112.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram110_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram112_run (by decide +kernel)

def box26397_14_gram110 : Tree 12 := .split 1 0x9274 2 4 (-95699615732347) box26397_14_gram111 box26397_14_gram112
private theorem box26397_14_gram110_checked : box26397_14_gram110.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram109_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram110_run box26397_14_gram110_left_eq box26397_14_gram110_right_eq box26397_14_gram111_checked box26397_14_gram112_checked

private def box26397_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram109_right.bind (run row26397Orientation.signs 16 0xb7545491b7819541753173909140714091307130b47670949074907276427042))).map Grid.toRows)
private def box26397_14_gram113_run0 : Option (Grid 12) := box26397_14_gram113_run0Rows.map Grid.ofRows
private theorem box26397_14_gram113_run0_eq : (box26397_14_gram109_right.bind (run row26397Orientation.signs 16 0xb7545491b7819541753173909140714091307130b47670949074907276427042)) = box26397_14_gram113_run0 := by decide +kernel

private theorem box26397_14_gram113_run : box26397_14_gram109_right.bind (run row26397Orientation.signs 16 0xb7545491b7819541753173909140714091307130b47670949074907276427042) = box26397_14_gram113_run0 :=
  box26397_14_gram113_run0_eq

def box26397_14_gram113 : Tree 12 := .close 16 0xb7545491b7819541753173909140714091307130b47670949074907276427042
private theorem box26397_14_gram113_checked : box26397_14_gram113.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram109_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram113_run (by decide +kernel)

def box26397_14_gram109 : Tree 12 := .split 0 0x0 4 7 (-62631685911922) box26397_14_gram110 box26397_14_gram113
private theorem box26397_14_gram109_checked : box26397_14_gram109.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram108_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram109_run box26397_14_gram109_left_eq box26397_14_gram109_right_eq box26397_14_gram110_checked box26397_14_gram113_checked

private def box26397_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram108_right.bind (run row26397Orientation.signs 3 0x709490727042))).map Grid.toRows)
private def box26397_14_gram114_run0 : Option (Grid 12) := box26397_14_gram114_run0Rows.map Grid.ofRows
private theorem box26397_14_gram114_run0_eq : (box26397_14_gram108_right.bind (run row26397Orientation.signs 3 0x709490727042)) = box26397_14_gram114_run0 := by decide +kernel

private theorem box26397_14_gram114_run : box26397_14_gram108_right.bind (run row26397Orientation.signs 3 0x709490727042) = box26397_14_gram114_run0 :=
  box26397_14_gram114_run0_eq

def box26397_14_gram114 : Tree 12 := .close 3 0x709490727042
private theorem box26397_14_gram114_checked : box26397_14_gram114.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram108_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram114_run (by decide +kernel)

def box26397_14_gram108 : Tree 12 := .split 1 0x9274 2 4 (-86139436664685) box26397_14_gram109 box26397_14_gram114
private theorem box26397_14_gram108_checked : box26397_14_gram108.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram107_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram108_run box26397_14_gram108_left_eq box26397_14_gram108_right_eq box26397_14_gram109_checked box26397_14_gram114_checked

private theorem box26397_14_gram115_run : box26397_14_gram107_right.bind (run row26397Orientation.signs 0 0x0) = box26397_14_gram107_right :=
  run_from_zero row26397Orientation.signs 0 box26397_14_gram107_right

private def box26397_14_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram107_right 0 0 2 4 (-86139436664685) false).map Grid.toRows)
private def box26397_14_gram115_left : Option (Grid 12) := box26397_14_gram115_leftRows.map Grid.ofRows
private theorem box26397_14_gram115_left_eq : splitChild? row26397Orientation.signs box26397_14_gram107_right 0 0 2 4 (-86139436664685) false = box26397_14_gram115_left := by decide +kernel

private def box26397_14_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram107_right 0 0 2 4 (-86139436664685) true).map Grid.toRows)
private def box26397_14_gram115_right : Option (Grid 12) := box26397_14_gram115_rightRows.map Grid.ofRows
private theorem box26397_14_gram115_right_eq : splitChild? row26397Orientation.signs box26397_14_gram107_right 0 0 2 4 (-86139436664685) true = box26397_14_gram115_right := by decide +kernel

private def box26397_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram115_left.bind (run row26397Orientation.signs 26 0xa176a1b5b1746174a7b3a6b3ba73ba53b7817341a640b340634071b8b174b074b0436042714071307320b4766074764270423240))).map Grid.toRows)
private def box26397_14_gram116_run0 : Option (Grid 12) := box26397_14_gram116_run0Rows.map Grid.ofRows
private theorem box26397_14_gram116_run0_eq : (box26397_14_gram115_left.bind (run row26397Orientation.signs 26 0xa176a1b5b1746174a7b3a6b3ba73ba53b7817341a640b340634071b8b174b074b0436042714071307320b4766074764270423240)) = box26397_14_gram116_run0 := by decide +kernel

private theorem box26397_14_gram116_run : box26397_14_gram115_left.bind (run row26397Orientation.signs 26 0xa176a1b5b1746174a7b3a6b3ba73ba53b7817341a640b340634071b8b174b074b0436042714071307320b4766074764270423240) = box26397_14_gram116_run0 :=
  box26397_14_gram116_run0_eq

def box26397_14_gram116 : Tree 12 := .close 26 0xa176a1b5b1746174a7b3a6b3ba73ba53b7817341a640b340634071b8b174b074b0436042714071307320b4766074764270423240
private theorem box26397_14_gram116_checked : box26397_14_gram116.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram115_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram116_run (by decide +kernel)

private def box26397_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram115_right.bind (run row26397Orientation.signs 26 0x71b575a4b1745471a490a740754075a9a487a087b476a78480439072b781b4718471547175317140713080b79274b07476427042))).map Grid.toRows)
private def box26397_14_gram117_run0 : Option (Grid 12) := box26397_14_gram117_run0Rows.map Grid.ofRows
private theorem box26397_14_gram117_run0_eq : (box26397_14_gram115_right.bind (run row26397Orientation.signs 26 0x71b575a4b1745471a490a740754075a9a487a087b476a78480439072b781b4718471547175317140713080b79274b07476427042)) = box26397_14_gram117_run0 := by decide +kernel

private theorem box26397_14_gram117_run : box26397_14_gram115_right.bind (run row26397Orientation.signs 26 0x71b575a4b1745471a490a740754075a9a487a087b476a78480439072b781b4718471547175317140713080b79274b07476427042) = box26397_14_gram117_run0 :=
  box26397_14_gram117_run0_eq

def box26397_14_gram117 : Tree 12 := .close 26 0x71b575a4b1745471a490a740754075a9a487a087b476a78480439072b781b4718471547175317140713080b79274b07476427042
private theorem box26397_14_gram117_checked : box26397_14_gram117.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram115_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram117_run (by decide +kernel)

def box26397_14_gram115 : Tree 12 := .split 0 0x0 2 4 (-86139436664685) box26397_14_gram116 box26397_14_gram117
private theorem box26397_14_gram115_checked : box26397_14_gram115.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram107_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram115_run box26397_14_gram115_left_eq box26397_14_gram115_right_eq box26397_14_gram116_checked box26397_14_gram117_checked

def box26397_14_gram107 : Tree 12 := .split 0 0x0 4 7 (-51347244694185) box26397_14_gram108 box26397_14_gram115
private theorem box26397_14_gram107_checked : box26397_14_gram107.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram106_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram107_run box26397_14_gram107_left_eq box26397_14_gram107_right_eq box26397_14_gram108_checked box26397_14_gram115_checked

private def box26397_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram106_right.bind (run row26397Orientation.signs 32 0xa094a074a054a453a0439072547150719241a470a740754071402130321075a9a08791745074a7938073a4535471734170417531327073407140712092747042))).map Grid.toRows)
private def box26397_14_gram118_run0 : Option (Grid 12) := box26397_14_gram118_run0Rows.map Grid.ofRows
private theorem box26397_14_gram118_run0_eq : (box26397_14_gram106_right.bind (run row26397Orientation.signs 32 0xa094a074a054a453a0439072547150719241a470a740754071402130321075a9a08791745074a7938073a4535471734170417531327073407140712092747042)) = box26397_14_gram118_run0 := by decide +kernel

private theorem box26397_14_gram118_run : box26397_14_gram106_right.bind (run row26397Orientation.signs 32 0xa094a074a054a453a0439072547150719241a470a740754071402130321075a9a08791745074a7938073a4535471734170417531327073407140712092747042) = box26397_14_gram118_run0 :=
  box26397_14_gram118_run0_eq

def box26397_14_gram118 : Tree 12 := .close 32 0xa094a074a054a453a0439072547150719241a470a740754071402130321075a9a08791745074a7938073a4535471734170417531327073407140712092747042
private theorem box26397_14_gram118_checked : box26397_14_gram118.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram106_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram118_run (by decide +kernel)

def box26397_14_gram106 : Tree 12 := .split 0 0x0 2 4 (-67019078529360) box26397_14_gram107 box26397_14_gram118
private theorem box26397_14_gram106_checked : box26397_14_gram106.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram90_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram106_run box26397_14_gram106_left_eq box26397_14_gram106_right_eq box26397_14_gram107_checked box26397_14_gram118_checked

def box26397_14_gram90 : Tree 12 := .split 0 0x0 4 7 (-73916127129659) box26397_14_gram91 box26397_14_gram106
theorem box26397_14_gram90_checked : box26397_14_gram90.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram90_run box26397_14_gram90_left_eq box26397_14_gram90_right_eq box26397_14_gram91_checked box26397_14_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
