module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram831_left.bind (run row27686Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27686_6_gram832_run0 : Option (Grid 12) := box27686_6_gram832_run0Rows.map Grid.ofRows
private theorem box27686_6_gram832_run0_eq : (box27686_6_gram831_left.bind (run row27686Orientation.signs 2 0x95415471)) = box27686_6_gram832_run0 := by decide +kernel

private theorem box27686_6_gram832_run : box27686_6_gram831_left.bind (run row27686Orientation.signs 2 0x95415471) = box27686_6_gram832_run0 :=
  box27686_6_gram832_run0_eq

private def box27686_6_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram832_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram832_left : Option (Grid 12) := box27686_6_gram832_leftRows.map Grid.ofRows
private theorem box27686_6_gram832_left_eq : splitChild? row27686Orientation.signs box27686_6_gram832_run0 0 0 1 10 (134486167441727) false = box27686_6_gram832_left := by decide +kernel

private def box27686_6_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram832_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram832_right : Option (Grid 12) := box27686_6_gram832_rightRows.map Grid.ofRows
private theorem box27686_6_gram832_right_eq : splitChild? row27686Orientation.signs box27686_6_gram832_run0 0 0 1 10 (134486167441727) true = box27686_6_gram832_right := by decide +kernel

private def box27686_6_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram832_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_6_gram833_run0 : Option (Grid 12) := box27686_6_gram833_run0Rows.map Grid.ofRows
private theorem box27686_6_gram833_run0_eq : (box27686_6_gram832_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_6_gram833_run0 := by decide +kernel

private theorem box27686_6_gram833_run : box27686_6_gram832_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_6_gram833_run0 :=
  box27686_6_gram833_run0_eq

private def box27686_6_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram833_run0 0 0 3 7 (72239506832321) false).map Grid.toRows)
private def box27686_6_gram833_left : Option (Grid 12) := box27686_6_gram833_leftRows.map Grid.ofRows
private theorem box27686_6_gram833_left_eq : splitChild? row27686Orientation.signs box27686_6_gram833_run0 0 0 3 7 (72239506832321) false = box27686_6_gram833_left := by decide +kernel

private def box27686_6_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram833_run0 0 0 3 7 (72239506832321) true).map Grid.toRows)
private def box27686_6_gram833_right : Option (Grid 12) := box27686_6_gram833_rightRows.map Grid.ofRows
private theorem box27686_6_gram833_right_eq : splitChild? row27686Orientation.signs box27686_6_gram833_run0 0 0 3 7 (72239506832321) true = box27686_6_gram833_right := by decide +kernel

private theorem box27686_6_gram834_run : box27686_6_gram833_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram833_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram833_left

private def box27686_6_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram833_left 0 0 1 7 (-52125635842168) false).map Grid.toRows)
private def box27686_6_gram834_left : Option (Grid 12) := box27686_6_gram834_leftRows.map Grid.ofRows
private theorem box27686_6_gram834_left_eq : splitChild? row27686Orientation.signs box27686_6_gram833_left 0 0 1 7 (-52125635842168) false = box27686_6_gram834_left := by decide +kernel

private def box27686_6_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram833_left 0 0 1 7 (-52125635842168) true).map Grid.toRows)
private def box27686_6_gram834_right : Option (Grid 12) := box27686_6_gram834_rightRows.map Grid.ofRows
private theorem box27686_6_gram834_right_eq : splitChild? row27686Orientation.signs box27686_6_gram833_left 0 0 1 7 (-52125635842168) true = box27686_6_gram834_right := by decide +kernel

private def box27686_6_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram834_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b781874184903270b398b198b183807387a190319840b398819391738073847187419031984084a7b794b18491749783807387a1819387419840849384a09140981080735371403187a38493a0739143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_6_gram835_run0 : Option (Grid 12) := box27686_6_gram835_run0Rows.map Grid.ofRows
private theorem box27686_6_gram835_run0_eq : (box27686_6_gram834_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b781874184903270b398b198b183807387a190319840b398819391738073847187419031984084a7b794b18491749783807387a1819387419840849384a09140981080735371403187a38493a0739143a07275a1a471a37143717031)) = box27686_6_gram835_run0 := by decide +kernel

private def box27686_6_gram835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram835_run0.bind (run row27686Orientation.signs 19 0x52b6b573b2735273b753b781874184903270b398b198b183807387a190319840b39881939173))).map Grid.toRows)
private def box27686_6_gram835_run32 : Option (Grid 12) := box27686_6_gram835_run32Rows.map Grid.ofRows
private theorem box27686_6_gram835_run32_eq : (box27686_6_gram835_run0.bind (run row27686Orientation.signs 19 0x52b6b573b2735273b753b781874184903270b398b198b183807387a190319840b39881939173)) = box27686_6_gram835_run32 := by decide +kernel

private theorem box27686_6_gram835_run : box27686_6_gram834_left.bind (run row27686Orientation.signs 51 0x52b6b573b2735273b753b781874184903270b398b198b183807387a190319840b398819391738073847187419031984084a7b794b18491749783807387a1819387419840849384a09140981080735371403187a38493a0739143a07275a1a471a37143717031) = box27686_6_gram835_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x52b6b573b2735273b753b781874184903270b398b198b183807387a190319840b398819391738073847187419031984084a7b794b18491749783807387a1819387419840849384a09140981080735371403187a38493a0739143a07275a1a471a37143717031 box27686_6_gram835_run0_eq (box27686_6_gram835_run32_eq)

def box27686_6_gram835 : Tree 12 := .close 51 0x52b6b573b2735273b753b781874184903270b398b198b183807387a190319840b398819391738073847187419031984084a7b794b18491749783807387a1819387419840849384a09140981080735371403187a38493a0739143a07275a1a471a37143717031
private theorem box27686_6_gram835_checked : box27686_6_gram835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram834_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram835_run (by decide +kernel)

private def box27686_6_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram834_right.bind (run row27686Orientation.signs 28 0x819398408493503198a084a0a94091406320a983217380739871537197314031327084a787a3a0739143a072607275a1a471a37143717031))).map Grid.toRows)
private def box27686_6_gram836_run0 : Option (Grid 12) := box27686_6_gram836_run0Rows.map Grid.ofRows
private theorem box27686_6_gram836_run0_eq : (box27686_6_gram834_right.bind (run row27686Orientation.signs 28 0x819398408493503198a084a0a94091406320a983217380739871537197314031327084a787a3a0739143a072607275a1a471a37143717031)) = box27686_6_gram836_run0 := by decide +kernel

private theorem box27686_6_gram836_run : box27686_6_gram834_right.bind (run row27686Orientation.signs 28 0x819398408493503198a084a0a94091406320a983217380739871537197314031327084a787a3a0739143a072607275a1a471a37143717031) = box27686_6_gram836_run0 :=
  box27686_6_gram836_run0_eq

private def box27686_6_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram836_run0 0 0 1 10 (122720377213218) false).map Grid.toRows)
private def box27686_6_gram836_left : Option (Grid 12) := box27686_6_gram836_leftRows.map Grid.ofRows
private theorem box27686_6_gram836_left_eq : splitChild? row27686Orientation.signs box27686_6_gram836_run0 0 0 1 10 (122720377213218) false = box27686_6_gram836_left := by decide +kernel

private def box27686_6_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram836_run0 0 0 1 10 (122720377213218) true).map Grid.toRows)
private def box27686_6_gram836_right : Option (Grid 12) := box27686_6_gram836_rightRows.map Grid.ofRows
private theorem box27686_6_gram836_right_eq : splitChild? row27686Orientation.signs box27686_6_gram836_run0 0 0 1 10 (122720377213218) true = box27686_6_gram836_right := by decide +kernel

private def box27686_6_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram836_left.bind (run row27686Orientation.signs 32 0x861086b961a960a996b861a5a685917497838573807387a196a185717051a6218621a940984061a5a6859174819397838573827380735073a653635287a184a1857153718741984091748193a9839783a2735273984387a175a184a1a471a371))).map Grid.toRows)
private def box27686_6_gram837_run0 : Option (Grid 12) := box27686_6_gram837_run0Rows.map Grid.ofRows
private theorem box27686_6_gram837_run0_eq : (box27686_6_gram836_left.bind (run row27686Orientation.signs 32 0x861086b961a960a996b861a5a685917497838573807387a196a185717051a6218621a940984061a5a6859174819397838573827380735073a653635287a184a1857153718741984091748193a9839783a2735273984387a175a184a1a471a371)) = box27686_6_gram837_run0 := by decide +kernel

private def box27686_6_gram837_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram837_run0.bind (run row27686Orientation.signs 16 0x861086b961a960a996b861a5a685917497838573807387a196a185717051a621))).map Grid.toRows)
private def box27686_6_gram837_run32 : Option (Grid 12) := box27686_6_gram837_run32Rows.map Grid.ofRows
private theorem box27686_6_gram837_run32_eq : (box27686_6_gram837_run0.bind (run row27686Orientation.signs 16 0x861086b961a960a996b861a5a685917497838573807387a196a185717051a621)) = box27686_6_gram837_run32 := by decide +kernel

private theorem box27686_6_gram837_run : box27686_6_gram836_left.bind (run row27686Orientation.signs 48 0x861086b961a960a996b861a5a685917497838573807387a196a185717051a6218621a940984061a5a6859174819397838573827380735073a653635287a184a1857153718741984091748193a9839783a2735273984387a175a184a1a471a371) = box27686_6_gram837_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x861086b961a960a996b861a5a685917497838573807387a196a185717051a6218621a940984061a5a6859174819397838573827380735073a653635287a184a1857153718741984091748193a9839783a2735273984387a175a184a1a471a371 box27686_6_gram837_run0_eq (box27686_6_gram837_run32_eq)

def box27686_6_gram837 : Tree 12 := .close 48 0x861086b961a960a996b861a5a685917497838573807387a196a185717051a6218621a940984061a5a6859174819397838573827380735073a653635287a184a1857153718741984091748193a9839783a2735273984387a175a184a1a471a371
private theorem box27686_6_gram837_checked : box27686_6_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram836_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram837_run (by decide +kernel)

private def box27686_6_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram836_right.bind (run row27686Orientation.signs 32 0x826186b996b861a598a38193827396719731a621862132a0a9409840914061a581939783a27382732173a0738073a6537653984391436352847153717051403132a043a787a3a2735273a073507387a175a1a471a371))).map Grid.toRows)
private def box27686_6_gram838_run0 : Option (Grid 12) := box27686_6_gram838_run0Rows.map Grid.ofRows
private theorem box27686_6_gram838_run0_eq : (box27686_6_gram836_right.bind (run row27686Orientation.signs 32 0x826186b996b861a598a38193827396719731a621862132a0a9409840914061a581939783a27382732173a0738073a6537653984391436352847153717051403132a043a787a3a2735273a073507387a175a1a471a371)) = box27686_6_gram838_run0 := by decide +kernel

private def box27686_6_gram838_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram838_run0.bind (run row27686Orientation.signs 11 0x826186b996b861a598a38193827396719731a6218621))).map Grid.toRows)
private def box27686_6_gram838_run32 : Option (Grid 12) := box27686_6_gram838_run32Rows.map Grid.ofRows
private theorem box27686_6_gram838_run32_eq : (box27686_6_gram838_run0.bind (run row27686Orientation.signs 11 0x826186b996b861a598a38193827396719731a6218621)) = box27686_6_gram838_run32 := by decide +kernel

private theorem box27686_6_gram838_run : box27686_6_gram836_right.bind (run row27686Orientation.signs 43 0x826186b996b861a598a38193827396719731a621862132a0a9409840914061a581939783a27382732173a0738073a6537653984391436352847153717051403132a043a787a3a2735273a073507387a175a1a471a371) = box27686_6_gram838_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x826186b996b861a598a38193827396719731a621862132a0a9409840914061a581939783a27382732173a0738073a6537653984391436352847153717051403132a043a787a3a2735273a073507387a175a1a471a371 box27686_6_gram838_run0_eq (box27686_6_gram838_run32_eq)

def box27686_6_gram838 : Tree 12 := .close 43 0x826186b996b861a598a38193827396719731a621862132a0a9409840914061a581939783a27382732173a0738073a6537653984391436352847153717051403132a043a787a3a2735273a073507387a175a1a471a371
private theorem box27686_6_gram838_checked : box27686_6_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram836_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram838_run (by decide +kernel)

def box27686_6_gram836 : Tree 12 := .split 28 0x819398408493503198a084a0a94091406320a983217380739871537197314031327084a787a3a0739143a072607275a1a471a37143717031 1 10 (122720377213218) box27686_6_gram837 box27686_6_gram838
private theorem box27686_6_gram836_checked : box27686_6_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram834_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram836_run box27686_6_gram836_left_eq box27686_6_gram836_right_eq box27686_6_gram837_checked box27686_6_gram838_checked

def box27686_6_gram834 : Tree 12 := .split 0 0x0 1 7 (-52125635842168) box27686_6_gram835 box27686_6_gram836
private theorem box27686_6_gram834_checked : box27686_6_gram834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram833_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram834_run box27686_6_gram834_left_eq box27686_6_gram834_right_eq box27686_6_gram835_checked box27686_6_gram836_checked

private theorem box27686_6_gram839_run : box27686_6_gram833_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram833_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram833_right

private def box27686_6_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram833_right 0 0 1 7 (-52125635842168) false).map Grid.toRows)
private def box27686_6_gram839_left : Option (Grid 12) := box27686_6_gram839_leftRows.map Grid.ofRows
private theorem box27686_6_gram839_left_eq : splitChild? row27686Orientation.signs box27686_6_gram833_right 0 0 1 7 (-52125635842168) false = box27686_6_gram839_left := by decide +kernel

private def box27686_6_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram833_right 0 0 1 7 (-52125635842168) true).map Grid.toRows)
private def box27686_6_gram839_right : Option (Grid 12) := box27686_6_gram839_rightRows.map Grid.ofRows
private theorem box27686_6_gram839_right_eq : splitChild? row27686Orientation.signs box27686_6_gram833_right 0 0 1 7 (-52125635842168) true = box27686_6_gram839_right := by decide +kernel

private def box27686_6_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram839_left.bind (run row27686Orientation.signs 32 0x52b6b584b573b2735273b781b481857184718741849032709840b398b19884a77094b1849174b7939783b183807387a190319840b398819391738073847187419031984084a79174978387a1874184938193984398a084a0a9408493807354714031981087a380a3a0739143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_6_gram840_run0 : Option (Grid 12) := box27686_6_gram840_run0Rows.map Grid.ofRows
private theorem box27686_6_gram840_run0_eq : (box27686_6_gram839_left.bind (run row27686Orientation.signs 32 0x52b6b584b573b2735273b781b481857184718741849032709840b398b19884a77094b1849174b7939783b183807387a190319840b398819391738073847187419031984084a79174978387a1874184938193984398a084a0a9408493807354714031981087a380a3a0739143a07275a1a471a37143717031)) = box27686_6_gram840_run0 := by decide +kernel

private def box27686_6_gram840_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram840_run0.bind (run row27686Orientation.signs 28 0x52b6b584b573b2735273b781b481857184718741849032709840b398b19884a77094b1849174b7939783b183807387a190319840b3988193))).map Grid.toRows)
private def box27686_6_gram840_run32 : Option (Grid 12) := box27686_6_gram840_run32Rows.map Grid.ofRows
private theorem box27686_6_gram840_run32_eq : (box27686_6_gram840_run0.bind (run row27686Orientation.signs 28 0x52b6b584b573b2735273b781b481857184718741849032709840b398b19884a77094b1849174b7939783b183807387a190319840b3988193)) = box27686_6_gram840_run32 := by decide +kernel

private theorem box27686_6_gram840_run : box27686_6_gram839_left.bind (run row27686Orientation.signs 60 0x52b6b584b573b2735273b781b481857184718741849032709840b398b19884a77094b1849174b7939783b183807387a190319840b398819391738073847187419031984084a79174978387a1874184938193984398a084a0a9408493807354714031981087a380a3a0739143a07275a1a471a37143717031) = box27686_6_gram840_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x52b6b584b573b2735273b781b481857184718741849032709840b398b19884a77094b1849174b7939783b183807387a190319840b398819391738073847187419031984084a79174978387a1874184938193984398a084a0a9408493807354714031981087a380a3a0739143a07275a1a471a37143717031 box27686_6_gram840_run0_eq (box27686_6_gram840_run32_eq)

def box27686_6_gram840 : Tree 12 := .close 60 0x52b6b584b573b2735273b781b481857184718741849032709840b398b19884a77094b1849174b7939783b183807387a190319840b398819391738073847187419031984084a79174978387a1874184938193984398a084a0a9408493807354714031981087a380a3a0739143a07275a1a471a37143717031
private theorem box27686_6_gram840_checked : box27686_6_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram839_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram840_run (by decide +kernel)

private def box27686_6_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram839_right.bind (run row27686Orientation.signs 18 0x81939840849384a0984080734031327084a787a3a0739143a0726072a471a37143717031))).map Grid.toRows)
private def box27686_6_gram841_run0 : Option (Grid 12) := box27686_6_gram841_run0Rows.map Grid.ofRows
private theorem box27686_6_gram841_run0_eq : (box27686_6_gram839_right.bind (run row27686Orientation.signs 18 0x81939840849384a0984080734031327084a787a3a0739143a0726072a471a37143717031)) = box27686_6_gram841_run0 := by decide +kernel

private theorem box27686_6_gram841_run : box27686_6_gram839_right.bind (run row27686Orientation.signs 18 0x81939840849384a0984080734031327084a787a3a0739143a0726072a471a37143717031) = box27686_6_gram841_run0 :=
  box27686_6_gram841_run0_eq

private def box27686_6_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram841_run0 0 0 1 10 (122720377213218) false).map Grid.toRows)
private def box27686_6_gram841_left : Option (Grid 12) := box27686_6_gram841_leftRows.map Grid.ofRows
private theorem box27686_6_gram841_left_eq : splitChild? row27686Orientation.signs box27686_6_gram841_run0 0 0 1 10 (122720377213218) false = box27686_6_gram841_left := by decide +kernel

private def box27686_6_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram841_run0 0 0 1 10 (122720377213218) true).map Grid.toRows)
private def box27686_6_gram841_right : Option (Grid 12) := box27686_6_gram841_rightRows.map Grid.ofRows
private theorem box27686_6_gram841_right_eq : splitChild? row27686Orientation.signs box27686_6_gram841_run0 0 0 1 10 (122720377213218) true = box27686_6_gram841_right := by decide +kernel

private def box27686_6_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram841_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b78187418490b398b1989174b2a39783b183807387a190319840b398b1848493819352739173847153719840b79491749783a273807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_6_gram842_run0 : Option (Grid 12) := box27686_6_gram842_run0Rows.map Grid.ofRows
private theorem box27686_6_gram842_run0_eq : (box27686_6_gram841_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b78187418490b398b1989174b2a39783b183807387a190319840b398b1848493819352739173847153719840b79491749783a273807387a175a184a1a471a371)) = box27686_6_gram842_run0 := by decide +kernel

private def box27686_6_gram842_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram842_run0.bind (run row27686Orientation.signs 3 0x52b6b573b273))).map Grid.toRows)
private def box27686_6_gram842_run32 : Option (Grid 12) := box27686_6_gram842_run32Rows.map Grid.ofRows
private theorem box27686_6_gram842_run32_eq : (box27686_6_gram842_run0.bind (run row27686Orientation.signs 3 0x52b6b573b273)) = box27686_6_gram842_run32 := by decide +kernel

private theorem box27686_6_gram842_run : box27686_6_gram841_left.bind (run row27686Orientation.signs 35 0x52b6b573b273b78187418490b398b1989174b2a39783b183807387a190319840b398b1848493819352739173847153719840b79491749783a273807387a175a184a1a471a371) = box27686_6_gram842_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52b6b573b273b78187418490b398b1989174b2a39783b183807387a190319840b398b1848493819352739173847153719840b79491749783a273807387a175a184a1a471a371 box27686_6_gram842_run0_eq (box27686_6_gram842_run32_eq)

def box27686_6_gram842 : Tree 12 := .close 35 0x52b6b573b273b78187418490b398b1989174b2a39783b183807387a190319840b398b1848493819352739173847153719840b79491749783a273807387a175a184a1a471a371
private theorem box27686_6_gram842_checked : box27686_6_gram842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram841_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram842_run (by decide +kernel)

private def box27686_6_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram841_right.bind (run row27686Orientation.signs 32 0x7691967197617621762060a996b861a52173a621862132a0a940984082a721a761a5a273827321738073a653635287a18471a0519731503132a0632084938193a27352735073914390435371403132a0984043a7a273a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_6_gram843_run0 : Option (Grid 12) := box27686_6_gram843_run0Rows.map Grid.ofRows
private theorem box27686_6_gram843_run0_eq : (box27686_6_gram841_right.bind (run row27686Orientation.signs 32 0x7691967197617621762060a996b861a52173a621862132a0a940984082a721a761a5a273827321738073a653635287a18471a0519731503132a0632084938193a27352735073914390435371403132a0984043a7a273a073807387a175a1a471a371)) = box27686_6_gram843_run0 := by decide +kernel

private def box27686_6_gram843_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram843_run0.bind (run row27686Orientation.signs 17 0x7691967197617621762060a996b861a52173a621862132a0a940984082a721a761a5))).map Grid.toRows)
private def box27686_6_gram843_run32 : Option (Grid 12) := box27686_6_gram843_run32Rows.map Grid.ofRows
private theorem box27686_6_gram843_run32_eq : (box27686_6_gram843_run0.bind (run row27686Orientation.signs 17 0x7691967197617621762060a996b861a52173a621862132a0a940984082a721a761a5)) = box27686_6_gram843_run32 := by decide +kernel

private theorem box27686_6_gram843_run : box27686_6_gram841_right.bind (run row27686Orientation.signs 49 0x7691967197617621762060a996b861a52173a621862132a0a940984082a721a761a5a273827321738073a653635287a18471a0519731503132a0632084938193a27352735073914390435371403132a0984043a7a273a073807387a175a1a471a371) = box27686_6_gram843_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x7691967197617621762060a996b861a52173a621862132a0a940984082a721a761a5a273827321738073a653635287a18471a0519731503132a0632084938193a27352735073914390435371403132a0984043a7a273a073807387a175a1a471a371 box27686_6_gram843_run0_eq (box27686_6_gram843_run32_eq)

def box27686_6_gram843 : Tree 12 := .close 49 0x7691967197617621762060a996b861a52173a621862132a0a940984082a721a761a5a273827321738073a653635287a18471a0519731503132a0632084938193a27352735073914390435371403132a0984043a7a273a073807387a175a1a471a371
private theorem box27686_6_gram843_checked : box27686_6_gram843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram841_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram843_run (by decide +kernel)

def box27686_6_gram841 : Tree 12 := .split 18 0x81939840849384a0984080734031327084a787a3a0739143a0726072a471a37143717031 1 10 (122720377213218) box27686_6_gram842 box27686_6_gram843
private theorem box27686_6_gram841_checked : box27686_6_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram839_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram841_run box27686_6_gram841_left_eq box27686_6_gram841_right_eq box27686_6_gram842_checked box27686_6_gram843_checked

def box27686_6_gram839 : Tree 12 := .split 0 0x0 1 7 (-52125635842168) box27686_6_gram840 box27686_6_gram841
private theorem box27686_6_gram839_checked : box27686_6_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram833_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram839_run box27686_6_gram839_left_eq box27686_6_gram839_right_eq box27686_6_gram840_checked box27686_6_gram841_checked

def box27686_6_gram833 : Tree 12 := .split 3 0x43a7a471a371 3 7 (72239506832321) box27686_6_gram834 box27686_6_gram839
private theorem box27686_6_gram833_checked : box27686_6_gram833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram832_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram833_run box27686_6_gram833_left_eq box27686_6_gram833_right_eq box27686_6_gram834_checked box27686_6_gram839_checked

private def box27686_6_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram832_right.bind (run row27686Orientation.signs 3 0x923061a5a471))).map Grid.toRows)
private def box27686_6_gram844_run0 : Option (Grid 12) := box27686_6_gram844_run0Rows.map Grid.ofRows
private theorem box27686_6_gram844_run0_eq : (box27686_6_gram832_right.bind (run row27686Orientation.signs 3 0x923061a5a471)) = box27686_6_gram844_run0 := by decide +kernel

private theorem box27686_6_gram844_run : box27686_6_gram832_right.bind (run row27686Orientation.signs 3 0x923061a5a471) = box27686_6_gram844_run0 :=
  box27686_6_gram844_run0_eq

private def box27686_6_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram844_run0 0 0 3 7 (72239506832321) false).map Grid.toRows)
private def box27686_6_gram844_left : Option (Grid 12) := box27686_6_gram844_leftRows.map Grid.ofRows
private theorem box27686_6_gram844_left_eq : splitChild? row27686Orientation.signs box27686_6_gram844_run0 0 0 3 7 (72239506832321) false = box27686_6_gram844_left := by decide +kernel

private def box27686_6_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram844_run0 0 0 3 7 (72239506832321) true).map Grid.toRows)
private def box27686_6_gram844_right : Option (Grid 12) := box27686_6_gram844_rightRows.map Grid.ofRows
private theorem box27686_6_gram844_right_eq : splitChild? row27686Orientation.signs box27686_6_gram844_run0 0 0 3 7 (72239506832321) true = box27686_6_gram844_right := by decide +kernel

private def box27686_6_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram844_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031))).map Grid.toRows)
private def box27686_6_gram845_run0 : Option (Grid 12) := box27686_6_gram845_run0Rows.map Grid.ofRows
private theorem box27686_6_gram845_run0_eq : (box27686_6_gram844_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031)) = box27686_6_gram845_run0 := by decide +kernel

private theorem box27686_6_gram845_run : box27686_6_gram844_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031) = box27686_6_gram845_run0 :=
  box27686_6_gram845_run0_eq

private def box27686_6_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram845_run0 0 0 1 7 (-52125635842168) false).map Grid.toRows)
private def box27686_6_gram845_left : Option (Grid 12) := box27686_6_gram845_leftRows.map Grid.ofRows
private theorem box27686_6_gram845_left_eq : splitChild? row27686Orientation.signs box27686_6_gram845_run0 0 0 1 7 (-52125635842168) false = box27686_6_gram845_left := by decide +kernel

private def box27686_6_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram845_run0 0 0 1 7 (-52125635842168) true).map Grid.toRows)
private def box27686_6_gram845_right : Option (Grid 12) := box27686_6_gram845_rightRows.map Grid.ofRows
private theorem box27686_6_gram845_right_eq : splitChild? row27686Orientation.signs box27686_6_gram845_run0 0 0 1 7 (-52125635842168) true = box27686_6_gram845_right := by decide +kernel

private def box27686_6_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram845_left.bind (run row27686Orientation.signs 15 0x637297315031914053714031327043a750739143a07275a1a47143717031))).map Grid.toRows)
private def box27686_6_gram846_run0 : Option (Grid 12) := box27686_6_gram846_run0Rows.map Grid.ofRows
private theorem box27686_6_gram846_run0_eq : (box27686_6_gram845_left.bind (run row27686Orientation.signs 15 0x637297315031914053714031327043a750739143a07275a1a47143717031)) = box27686_6_gram846_run0 := by decide +kernel

private theorem box27686_6_gram846_run : box27686_6_gram845_left.bind (run row27686Orientation.signs 15 0x637297315031914053714031327043a750739143a07275a1a47143717031) = box27686_6_gram846_run0 :=
  box27686_6_gram846_run0_eq

private def box27686_6_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram846_run0 0 0 1 10 (146251957670235) false).map Grid.toRows)
private def box27686_6_gram846_left : Option (Grid 12) := box27686_6_gram846_leftRows.map Grid.ofRows
private theorem box27686_6_gram846_left_eq : splitChild? row27686Orientation.signs box27686_6_gram846_run0 0 0 1 10 (146251957670235) false = box27686_6_gram846_left := by decide +kernel

private def box27686_6_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram846_run0 0 0 1 10 (146251957670235) true).map Grid.toRows)
private def box27686_6_gram846_right : Option (Grid 12) := box27686_6_gram846_rightRows.map Grid.ofRows
private theorem box27686_6_gram846_right_eq : splitChild? row27686Orientation.signs box27686_6_gram846_run0 0 0 1 10 (146251957670235) true = box27686_6_gram846_right := by decide +kernel

private def box27686_6_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram846_left.bind (run row27686Orientation.signs 32 0xa965a693a983a3829562967163718261762192a032a0a94086b996b861a58193217396719571a0515031a621862132a098409740914061a582a384938193a9839783a2738273527321738073a6537653984391439043635284715371403132a08490984084a743a7a67587a380a3a2735273807387a175a1a471a371a051))).map Grid.toRows)
private def box27686_6_gram847_run0 : Option (Grid 12) := box27686_6_gram847_run0Rows.map Grid.ofRows
private theorem box27686_6_gram847_run0_eq : (box27686_6_gram846_left.bind (run row27686Orientation.signs 32 0xa965a693a983a3829562967163718261762192a032a0a94086b996b861a58193217396719571a0515031a621862132a098409740914061a582a384938193a9839783a2738273527321738073a6537653984391439043635284715371403132a08490984084a743a7a67587a380a3a2735273807387a175a1a471a371a051)) = box27686_6_gram847_run0 := by decide +kernel

private def box27686_6_gram847_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram847_run0.bind (run row27686Orientation.signs 31 0xa965a693a983a3829562967163718261762192a032a0a94086b996b861a58193217396719571a0515031a621862132a098409740914061a582a384938193))).map Grid.toRows)
private def box27686_6_gram847_run32 : Option (Grid 12) := box27686_6_gram847_run32Rows.map Grid.ofRows
private theorem box27686_6_gram847_run32_eq : (box27686_6_gram847_run0.bind (run row27686Orientation.signs 31 0xa965a693a983a3829562967163718261762192a032a0a94086b996b861a58193217396719571a0515031a621862132a098409740914061a582a384938193)) = box27686_6_gram847_run32 := by decide +kernel

private theorem box27686_6_gram847_run : box27686_6_gram846_left.bind (run row27686Orientation.signs 63 0xa965a693a983a3829562967163718261762192a032a0a94086b996b861a58193217396719571a0515031a621862132a098409740914061a582a384938193a9839783a2738273527321738073a6537653984391439043635284715371403132a08490984084a743a7a67587a380a3a2735273807387a175a1a471a371a051) = box27686_6_gram847_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xa965a693a983a3829562967163718261762192a032a0a94086b996b861a58193217396719571a0515031a621862132a098409740914061a582a384938193a9839783a2738273527321738073a6537653984391439043635284715371403132a08490984084a743a7a67587a380a3a2735273807387a175a1a471a371a051 box27686_6_gram847_run0_eq (box27686_6_gram847_run32_eq)

def box27686_6_gram847 : Tree 12 := .close 63 0xa965a693a983a3829562967163718261762192a032a0a94086b996b861a58193217396719571a0515031a621862132a098409740914061a582a384938193a9839783a2738273527321738073a6537653984391439043635284715371403132a08490984084a743a7a67587a380a3a2735273807387a175a1a471a371a051
private theorem box27686_6_gram847_checked : box27686_6_gram847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram846_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram847_run (by decide +kernel)

private def box27686_6_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram846_right.bind (run row27686Orientation.signs 32 0x98b686a5a693a9838573a382a3728732967182617621632198a082a032a0a940974086b961a5967587a390a380a32173914370a2a37296719571a05150314031a621762132a0a9409840974084a743a721a761a587a3a27321738073a6537653a37263525371974132a0a67587a3a273527387a175a1a471a371a051))).map Grid.toRows)
private def box27686_6_gram848_run0 : Option (Grid 12) := box27686_6_gram848_run0Rows.map Grid.ofRows
private theorem box27686_6_gram848_run0_eq : (box27686_6_gram846_right.bind (run row27686Orientation.signs 32 0x98b686a5a693a9838573a382a3728732967182617621632198a082a032a0a940974086b961a5967587a390a380a32173914370a2a37296719571a05150314031a621762132a0a9409840974084a743a721a761a587a3a27321738073a6537653a37263525371974132a0a67587a3a273527387a175a1a471a371a051)) = box27686_6_gram848_run0 := by decide +kernel

private def box27686_6_gram848_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram848_run0.bind (run row27686Orientation.signs 30 0x98b686a5a693a9838573a382a3728732967182617621632198a082a032a0a940974086b961a5967587a390a380a32173914370a2a37296719571a051))).map Grid.toRows)
private def box27686_6_gram848_run32 : Option (Grid 12) := box27686_6_gram848_run32Rows.map Grid.ofRows
private theorem box27686_6_gram848_run32_eq : (box27686_6_gram848_run0.bind (run row27686Orientation.signs 30 0x98b686a5a693a9838573a382a3728732967182617621632198a082a032a0a940974086b961a5967587a390a380a32173914370a2a37296719571a051)) = box27686_6_gram848_run32 := by decide +kernel

private theorem box27686_6_gram848_run : box27686_6_gram846_right.bind (run row27686Orientation.signs 62 0x98b686a5a693a9838573a382a3728732967182617621632198a082a032a0a940974086b961a5967587a390a380a32173914370a2a37296719571a05150314031a621762132a0a9409840974084a743a721a761a587a3a27321738073a6537653a37263525371974132a0a67587a3a273527387a175a1a471a371a051) = box27686_6_gram848_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x98b686a5a693a9838573a382a3728732967182617621632198a082a032a0a940974086b961a5967587a390a380a32173914370a2a37296719571a05150314031a621762132a0a9409840974084a743a721a761a587a3a27321738073a6537653a37263525371974132a0a67587a3a273527387a175a1a471a371a051 box27686_6_gram848_run0_eq (box27686_6_gram848_run32_eq)

def box27686_6_gram848 : Tree 12 := .close 62 0x98b686a5a693a9838573a382a3728732967182617621632198a082a032a0a940974086b961a5967587a390a380a32173914370a2a37296719571a05150314031a621762132a0a9409840974084a743a721a761a587a3a27321738073a6537653a37263525371974132a0a67587a3a273527387a175a1a471a371a051
private theorem box27686_6_gram848_checked : box27686_6_gram848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram846_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram848_run (by decide +kernel)

def box27686_6_gram846 : Tree 12 := .split 15 0x637297315031914053714031327043a750739143a07275a1a47143717031 1 10 (146251957670235) box27686_6_gram847 box27686_6_gram848
private theorem box27686_6_gram846_checked : box27686_6_gram846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram845_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram846_run box27686_6_gram846_left_eq box27686_6_gram846_right_eq box27686_6_gram847_checked box27686_6_gram848_checked

private def box27686_6_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram845_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371862198a0617582a3a27382738073a372762132a0a94021a761a587a3a2732173a073a6537653a372635270519731503132a0a27352735073a37263725371403132a0a273a0739143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_6_gram849_run0 : Option (Grid 12) := box27686_6_gram849_run0Rows.map Grid.ofRows
private theorem box27686_6_gram849_run0_eq : (box27686_6_gram845_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371862198a0617582a3a27382738073a372762132a0a94021a761a587a3a2732173a073a6537653a372635270519731503132a0a27352735073a37263725371403132a0a273a0739143a07275a1a471a37143717031)) = box27686_6_gram849_run0 := by decide +kernel

private def box27686_6_gram849_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram849_run0.bind (run row27686Orientation.signs 16 0x63b996b8b39898b696716371862198a0617582a3a27382738073a372762132a0))).map Grid.toRows)
private def box27686_6_gram849_run32 : Option (Grid 12) := box27686_6_gram849_run32Rows.map Grid.ofRows
private theorem box27686_6_gram849_run32_eq : (box27686_6_gram849_run0.bind (run row27686Orientation.signs 16 0x63b996b8b39898b696716371862198a0617582a3a27382738073a372762132a0)) = box27686_6_gram849_run32 := by decide +kernel

private theorem box27686_6_gram849_run : box27686_6_gram845_right.bind (run row27686Orientation.signs 48 0x63b996b8b39898b696716371862198a0617582a3a27382738073a372762132a0a94021a761a587a3a2732173a073a6537653a372635270519731503132a0a27352735073a37263725371403132a0a273a0739143a07275a1a471a37143717031) = box27686_6_gram849_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x63b996b8b39898b696716371862198a0617582a3a27382738073a372762132a0a94021a761a587a3a2732173a073a6537653a372635270519731503132a0a27352735073a37263725371403132a0a273a0739143a07275a1a471a37143717031 box27686_6_gram849_run0_eq (box27686_6_gram849_run32_eq)

def box27686_6_gram849 : Tree 12 := .close 48 0x63b996b8b39898b696716371862198a0617582a3a27382738073a372762132a0a94021a761a587a3a2732173a073a6537653a372635270519731503132a0a27352735073a37263725371403132a0a273a0739143a07275a1a471a37143717031
private theorem box27686_6_gram849_checked : box27686_6_gram849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram845_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram849_run (by decide +kernel)

def box27686_6_gram845 : Tree 12 := .split 4 0x327043a7a3717031 1 7 (-52125635842168) box27686_6_gram846 box27686_6_gram849
private theorem box27686_6_gram845_checked : box27686_6_gram845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram844_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram845_run box27686_6_gram845_left_eq box27686_6_gram845_right_eq box27686_6_gram846_checked box27686_6_gram849_checked

private def box27686_6_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram844_right.bind (run row27686Orientation.signs 4 0x327043a7a3717031))).map Grid.toRows)
private def box27686_6_gram850_run0 : Option (Grid 12) := box27686_6_gram850_run0Rows.map Grid.ofRows
private theorem box27686_6_gram850_run0_eq : (box27686_6_gram844_right.bind (run row27686Orientation.signs 4 0x327043a7a3717031)) = box27686_6_gram850_run0 := by decide +kernel

private theorem box27686_6_gram850_run : box27686_6_gram844_right.bind (run row27686Orientation.signs 4 0x327043a7a3717031) = box27686_6_gram850_run0 :=
  box27686_6_gram850_run0_eq

private def box27686_6_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram850_run0 0 0 1 7 (-52125635842168) false).map Grid.toRows)
private def box27686_6_gram850_left : Option (Grid 12) := box27686_6_gram850_leftRows.map Grid.ofRows
private theorem box27686_6_gram850_left_eq : splitChild? row27686Orientation.signs box27686_6_gram850_run0 0 0 1 7 (-52125635842168) false = box27686_6_gram850_left := by decide +kernel

private def box27686_6_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram850_run0 0 0 1 7 (-52125635842168) true).map Grid.toRows)
private def box27686_6_gram850_right : Option (Grid 12) := box27686_6_gram850_rightRows.map Grid.ofRows
private theorem box27686_6_gram850_right_eq : splitChild? row27686Orientation.signs box27686_6_gram850_run0 0 0 1 7 (-52125635842168) true = box27686_6_gram850_right := by decide +kernel

private def box27686_6_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram850_left.bind (run row27686Orientation.signs 10 0x503153719731327032a75073a07275a1a3717031))).map Grid.toRows)
private def box27686_6_gram851_run0 : Option (Grid 12) := box27686_6_gram851_run0Rows.map Grid.ofRows
private theorem box27686_6_gram851_run0_eq : (box27686_6_gram850_left.bind (run row27686Orientation.signs 10 0x503153719731327032a75073a07275a1a3717031)) = box27686_6_gram851_run0 := by decide +kernel

private theorem box27686_6_gram851_run : box27686_6_gram850_left.bind (run row27686Orientation.signs 10 0x503153719731327032a75073a07275a1a3717031) = box27686_6_gram851_run0 :=
  box27686_6_gram851_run0_eq

private def box27686_6_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram851_run0 0 0 1 10 (146251957670235) false).map Grid.toRows)
private def box27686_6_gram851_left : Option (Grid 12) := box27686_6_gram851_leftRows.map Grid.ofRows
private theorem box27686_6_gram851_left_eq : splitChild? row27686Orientation.signs box27686_6_gram851_run0 0 0 1 10 (146251957670235) false = box27686_6_gram851_left := by decide +kernel

private def box27686_6_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram851_run0 0 0 1 10 (146251957670235) true).map Grid.toRows)
private def box27686_6_gram851_right : Option (Grid 12) := box27686_6_gram851_rightRows.map Grid.ofRows
private theorem box27686_6_gram851_right_eq : splitChild? row27686Orientation.signs box27686_6_gram851_run0 0 0 1 10 (146251957670235) true = box27686_6_gram851_right := by decide +kernel

private def box27686_6_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram851_left.bind (run row27686Orientation.signs 32 0x98b69675967186217621984096b882a761a5a6537692635295718741862184a0978382738073637287a121a0984082a7819376929672a0518741503184a092a0a9409840974084938193a9839783527380739143904376a284715371403198a0a94084a743a787a380a3a27387a175a1a471a371a051))).map Grid.toRows)
private def box27686_6_gram852_run0 : Option (Grid 12) := box27686_6_gram852_run0Rows.map Grid.ofRows
private theorem box27686_6_gram852_run0_eq : (box27686_6_gram851_left.bind (run row27686Orientation.signs 32 0x98b69675967186217621984096b882a761a5a6537692635295718741862184a0978382738073637287a121a0984082a7819376929672a0518741503184a092a0a9409840974084938193a9839783527380739143904376a284715371403198a0a94084a743a787a380a3a27387a175a1a471a371a051)) = box27686_6_gram852_run0 := by decide +kernel

private def box27686_6_gram852_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram852_run0.bind (run row27686Orientation.signs 27 0x98b69675967186217621984096b882a761a5a6537692635295718741862184a0978382738073637287a121a0984082a7819376929672))).map Grid.toRows)
private def box27686_6_gram852_run32 : Option (Grid 12) := box27686_6_gram852_run32Rows.map Grid.ofRows
private theorem box27686_6_gram852_run32_eq : (box27686_6_gram852_run0.bind (run row27686Orientation.signs 27 0x98b69675967186217621984096b882a761a5a6537692635295718741862184a0978382738073637287a121a0984082a7819376929672)) = box27686_6_gram852_run32 := by decide +kernel

private theorem box27686_6_gram852_run : box27686_6_gram851_left.bind (run row27686Orientation.signs 59 0x98b69675967186217621984096b882a761a5a6537692635295718741862184a0978382738073637287a121a0984082a7819376929672a0518741503184a092a0a9409840974084938193a9839783527380739143904376a284715371403198a0a94084a743a787a380a3a27387a175a1a471a371a051) = box27686_6_gram852_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x98b69675967186217621984096b882a761a5a6537692635295718741862184a0978382738073637287a121a0984082a7819376929672a0518741503184a092a0a9409840974084938193a9839783527380739143904376a284715371403198a0a94084a743a787a380a3a27387a175a1a471a371a051 box27686_6_gram852_run0_eq (box27686_6_gram852_run32_eq)

def box27686_6_gram852 : Tree 12 := .close 59 0x98b69675967186217621984096b882a761a5a6537692635295718741862184a0978382738073637287a121a0984082a7819376929672a0518741503184a092a0a9409840974084938193a9839783527380739143904376a284715371403198a0a94084a743a787a380a3a27387a175a1a471a371a051
private theorem box27686_6_gram852_checked : box27686_6_gram852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram851_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram852_run (by decide +kernel)

private def box27686_6_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram851_right.bind (run row27686Orientation.signs 32 0x8197918798b686a5967597a387a395a385a3a983857395439143a372967195718571a6217621a321a94098402130321084a743a721a761a587a3a27380739143a3724031a62132a0213043a732a721a7a27354a1a471a371a051))).map Grid.toRows)
private def box27686_6_gram853_run0 : Option (Grid 12) := box27686_6_gram853_run0Rows.map Grid.ofRows
private theorem box27686_6_gram853_run0_eq : (box27686_6_gram851_right.bind (run row27686Orientation.signs 32 0x8197918798b686a5967597a387a395a385a3a983857395439143a372967195718571a6217621a321a94098402130321084a743a721a761a587a3a27380739143a3724031a62132a0213043a732a721a7a27354a1a471a371a051)) = box27686_6_gram853_run0 := by decide +kernel

private def box27686_6_gram853_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram853_run0.bind (run row27686Orientation.signs 13 0x8197918798b686a5967597a387a395a385a3a983857395439143))).map Grid.toRows)
private def box27686_6_gram853_run32 : Option (Grid 12) := box27686_6_gram853_run32Rows.map Grid.ofRows
private theorem box27686_6_gram853_run32_eq : (box27686_6_gram853_run0.bind (run row27686Orientation.signs 13 0x8197918798b686a5967597a387a395a385a3a983857395439143)) = box27686_6_gram853_run32 := by decide +kernel

private theorem box27686_6_gram853_run : box27686_6_gram851_right.bind (run row27686Orientation.signs 45 0x8197918798b686a5967597a387a395a385a3a983857395439143a372967195718571a6217621a321a94098402130321084a743a721a761a587a3a27380739143a3724031a62132a0213043a732a721a7a27354a1a471a371a051) = box27686_6_gram853_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x8197918798b686a5967597a387a395a385a3a983857395439143a372967195718571a6217621a321a94098402130321084a743a721a761a587a3a27380739143a3724031a62132a0213043a732a721a7a27354a1a471a371a051 box27686_6_gram853_run0_eq (box27686_6_gram853_run32_eq)

def box27686_6_gram853 : Tree 12 := .close 45 0x8197918798b686a5967597a387a395a385a3a983857395439143a372967195718571a6217621a321a94098402130321084a743a721a761a587a3a27380739143a3724031a62132a0213043a732a721a7a27354a1a471a371a051
private theorem box27686_6_gram853_checked : box27686_6_gram853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram851_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram853_run (by decide +kernel)

def box27686_6_gram851 : Tree 12 := .split 10 0x503153719731327032a75073a07275a1a3717031 1 10 (146251957670235) box27686_6_gram852 box27686_6_gram853
private theorem box27686_6_gram851_checked : box27686_6_gram851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram850_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram851_run box27686_6_gram851_left_eq box27686_6_gram851_right_eq box27686_6_gram852_checked box27686_6_gram853_checked

private def box27686_6_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram850_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759783954396718621762198a0a9402130321043a721a761a587a382a380a3a2738273a372a0515031a62132a02130321021a787a3a273a07350737653a37263729571547153719731403132a0213032a7a273a0739143a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_6_gram854_run0 : Option (Grid 12) := box27686_6_gram854_run0Rows.map Grid.ofRows
private theorem box27686_6_gram854_run0_eq : (box27686_6_gram850_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759783954396718621762198a0a9402130321043a721a761a587a382a380a3a2738273a372a0515031a62132a02130321021a787a3a273a07350737653a37263729571547153719731403132a0213032a7a273a0739143a07287a175a1a471a37143717031)) = box27686_6_gram854_run0 := by decide +kernel

private def box27686_6_gram854_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram854_run0.bind (run row27686Orientation.signs 22 0x86b996b898b696759783954396718621762198a0a9402130321043a721a761a587a382a380a3a2738273a372))).map Grid.toRows)
private def box27686_6_gram854_run32 : Option (Grid 12) := box27686_6_gram854_run32Rows.map Grid.ofRows
private theorem box27686_6_gram854_run32_eq : (box27686_6_gram854_run0.bind (run row27686Orientation.signs 22 0x86b996b898b696759783954396718621762198a0a9402130321043a721a761a587a382a380a3a2738273a372)) = box27686_6_gram854_run32 := by decide +kernel

private theorem box27686_6_gram854_run : box27686_6_gram850_right.bind (run row27686Orientation.signs 54 0x86b996b898b696759783954396718621762198a0a9402130321043a721a761a587a382a380a3a2738273a372a0515031a62132a02130321021a787a3a273a07350737653a37263729571547153719731403132a0213032a7a273a0739143a07287a175a1a471a37143717031) = box27686_6_gram854_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x86b996b898b696759783954396718621762198a0a9402130321043a721a761a587a382a380a3a2738273a372a0515031a62132a02130321021a787a3a273a07350737653a37263729571547153719731403132a0213032a7a273a0739143a07287a175a1a471a37143717031 box27686_6_gram854_run0_eq (box27686_6_gram854_run32_eq)

def box27686_6_gram854 : Tree 12 := .close 54 0x86b996b898b696759783954396718621762198a0a9402130321043a721a761a587a382a380a3a2738273a372a0515031a62132a02130321021a787a3a273a07350737653a37263729571547153719731403132a0213032a7a273a0739143a07287a175a1a471a37143717031
private theorem box27686_6_gram854_checked : box27686_6_gram854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram850_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram854_run (by decide +kernel)

def box27686_6_gram850 : Tree 12 := .split 4 0x327043a7a3717031 1 7 (-52125635842168) box27686_6_gram851 box27686_6_gram854
private theorem box27686_6_gram850_checked : box27686_6_gram850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram844_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram850_run box27686_6_gram850_left_eq box27686_6_gram850_right_eq box27686_6_gram851_checked box27686_6_gram854_checked

def box27686_6_gram844 : Tree 12 := .split 3 0x923061a5a471 3 7 (72239506832321) box27686_6_gram845 box27686_6_gram850
private theorem box27686_6_gram844_checked : box27686_6_gram844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram832_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram844_run box27686_6_gram844_left_eq box27686_6_gram844_right_eq box27686_6_gram845_checked box27686_6_gram850_checked

def box27686_6_gram832 : Tree 12 := .split 2 0x95415471 1 10 (134486167441727) box27686_6_gram833 box27686_6_gram844
theorem box27686_6_gram832_checked : box27686_6_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram831_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram832_run box27686_6_gram832_left_eq box27686_6_gram832_right_eq box27686_6_gram833_checked box27686_6_gram844_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
