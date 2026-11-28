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
private def box27686_6_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram733_left.bind (run row27686Orientation.signs 4 0x2130321021733210))).map Grid.toRows)
private def box27686_6_gram734_run0 : Option (Grid 12) := box27686_6_gram734_run0Rows.map Grid.ofRows
private theorem box27686_6_gram734_run0_eq : (box27686_6_gram733_left.bind (run row27686Orientation.signs 4 0x2130321021733210)) = box27686_6_gram734_run0 := by decide +kernel

private theorem box27686_6_gram734_run : box27686_6_gram733_left.bind (run row27686Orientation.signs 4 0x2130321021733210) = box27686_6_gram734_run0 :=
  box27686_6_gram734_run0_eq

private def box27686_6_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram734_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram734_left : Option (Grid 12) := box27686_6_gram734_leftRows.map Grid.ofRows
private theorem box27686_6_gram734_left_eq : splitChild? row27686Orientation.signs box27686_6_gram734_run0 0 0 1 10 (134486167441727) false = box27686_6_gram734_left := by decide +kernel

private def box27686_6_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram734_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram734_right : Option (Grid 12) := box27686_6_gram734_rightRows.map Grid.ofRows
private theorem box27686_6_gram734_right_eq : splitChild? row27686Orientation.signs box27686_6_gram734_run0 0 0 1 10 (134486167441727) true = box27686_6_gram734_right := by decide +kernel

private def box27686_6_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram734_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371))).map Grid.toRows)
private def box27686_6_gram735_run0 : Option (Grid 12) := box27686_6_gram735_run0Rows.map Grid.ofRows
private theorem box27686_6_gram735_run0_eq : (box27686_6_gram734_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371)) = box27686_6_gram735_run0 := by decide +kernel

private theorem box27686_6_gram735_run : box27686_6_gram734_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371) = box27686_6_gram735_run0 :=
  box27686_6_gram735_run0_eq

private def box27686_6_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram735_run0 0 0 3 7 (48086524654056) false).map Grid.toRows)
private def box27686_6_gram735_left : Option (Grid 12) := box27686_6_gram735_leftRows.map Grid.ofRows
private theorem box27686_6_gram735_left_eq : splitChild? row27686Orientation.signs box27686_6_gram735_run0 0 0 3 7 (48086524654056) false = box27686_6_gram735_left := by decide +kernel

private def box27686_6_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram735_run0 0 0 3 7 (48086524654056) true).map Grid.toRows)
private def box27686_6_gram735_right : Option (Grid 12) := box27686_6_gram735_rightRows.map Grid.ofRows
private theorem box27686_6_gram735_right_eq : splitChild? row27686Orientation.signs box27686_6_gram735_run0 0 0 3 7 (48086524654056) true = box27686_6_gram735_right := by decide +kernel

private def box27686_6_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram735_left.bind (run row27686Orientation.signs 32 0x61a5217376a2a6212130321061a5a6212130321061a5a2732173a621213032102130321061a5a2732173a65363529140213032105273217363724031213032102173a37153714371))).map Grid.toRows)
private def box27686_6_gram736_run0 : Option (Grid 12) := box27686_6_gram736_run0Rows.map Grid.ofRows
private theorem box27686_6_gram736_run0_eq : (box27686_6_gram735_left.bind (run row27686Orientation.signs 32 0x61a5217376a2a6212130321061a5a6212130321061a5a2732173a621213032102130321061a5a2732173a65363529140213032105273217363724031213032102173a37153714371)) = box27686_6_gram736_run0 := by decide +kernel

private def box27686_6_gram736_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram736_run0.bind (run row27686Orientation.signs 4 0x61a5217376a2a621))).map Grid.toRows)
private def box27686_6_gram736_run32 : Option (Grid 12) := box27686_6_gram736_run32Rows.map Grid.ofRows
private theorem box27686_6_gram736_run32_eq : (box27686_6_gram736_run0.bind (run row27686Orientation.signs 4 0x61a5217376a2a621)) = box27686_6_gram736_run32 := by decide +kernel

private theorem box27686_6_gram736_run : box27686_6_gram735_left.bind (run row27686Orientation.signs 36 0x61a5217376a2a6212130321061a5a6212130321061a5a2732173a621213032102130321061a5a2732173a65363529140213032105273217363724031213032102173a37153714371) = box27686_6_gram736_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x61a5217376a2a6212130321061a5a6212130321061a5a2732173a621213032102130321061a5a2732173a65363529140213032105273217363724031213032102173a37153714371 box27686_6_gram736_run0_eq (box27686_6_gram736_run32_eq)

private def box27686_6_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram736_run32 0 0 1 7 (-52125635842168) false).map Grid.toRows)
private def box27686_6_gram736_left : Option (Grid 12) := box27686_6_gram736_leftRows.map Grid.ofRows
private theorem box27686_6_gram736_left_eq : splitChild? row27686Orientation.signs box27686_6_gram736_run32 0 0 1 7 (-52125635842168) false = box27686_6_gram736_left := by decide +kernel

private def box27686_6_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram736_run32 0 0 1 7 (-52125635842168) true).map Grid.toRows)
private def box27686_6_gram736_right : Option (Grid 12) := box27686_6_gram736_rightRows.map Grid.ofRows
private theorem box27686_6_gram736_right_eq : splitChild? row27686Orientation.signs box27686_6_gram736_run32 0 0 1 7 (-52125635842168) true = box27686_6_gram736_right := by decide +kernel

private def box27686_6_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram736_left.bind (run row27686Orientation.signs 25 0x826186b996b898b661a58273217398719671867197419731a6217621321061a587a3a27321739143a3714371a62121303210))).map Grid.toRows)
private def box27686_6_gram737_run0 : Option (Grid 12) := box27686_6_gram737_run0Rows.map Grid.ofRows
private theorem box27686_6_gram737_run0_eq : (box27686_6_gram736_left.bind (run row27686Orientation.signs 25 0x826186b996b898b661a58273217398719671867197419731a6217621321061a587a3a27321739143a3714371a62121303210)) = box27686_6_gram737_run0 := by decide +kernel

private theorem box27686_6_gram737_run : box27686_6_gram736_left.bind (run row27686Orientation.signs 25 0x826186b996b898b661a58273217398719671867197419731a6217621321061a587a3a27321739143a3714371a62121303210) = box27686_6_gram737_run0 :=
  box27686_6_gram737_run0_eq

def box27686_6_gram737 : Tree 12 := .close 25 0x826186b996b898b661a58273217398719671867197419731a6217621321061a587a3a27321739143a3714371a62121303210
private theorem box27686_6_gram737_checked : box27686_6_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram736_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram737_run (by decide +kernel)

private def box27686_6_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram736_right.bind (run row27686Orientation.signs 20 0x63b996b8b39898b698719671867163719731762121303210617587a32173914375a1a37143717621))).map Grid.toRows)
private def box27686_6_gram738_run0 : Option (Grid 12) := box27686_6_gram738_run0Rows.map Grid.ofRows
private theorem box27686_6_gram738_run0_eq : (box27686_6_gram736_right.bind (run row27686Orientation.signs 20 0x63b996b8b39898b698719671867163719731762121303210617587a32173914375a1a37143717621)) = box27686_6_gram738_run0 := by decide +kernel

private theorem box27686_6_gram738_run : box27686_6_gram736_right.bind (run row27686Orientation.signs 20 0x63b996b8b39898b698719671867163719731762121303210617587a32173914375a1a37143717621) = box27686_6_gram738_run0 :=
  box27686_6_gram738_run0_eq

def box27686_6_gram738 : Tree 12 := .close 20 0x63b996b8b39898b698719671867163719731762121303210617587a32173914375a1a37143717621
private theorem box27686_6_gram738_checked : box27686_6_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram736_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram738_run (by decide +kernel)

def box27686_6_gram736 : Tree 12 := .split 36 0x61a5217376a2a6212130321061a5a6212130321061a5a2732173a621213032102130321061a5a2732173a65363529140213032105273217363724031213032102173a37153714371 1 7 (-52125635842168) box27686_6_gram737 box27686_6_gram738
private theorem box27686_6_gram736_checked : box27686_6_gram736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram735_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram736_run box27686_6_gram736_left_eq box27686_6_gram736_right_eq box27686_6_gram737_checked box27686_6_gram738_checked

private def box27686_6_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram735_right.bind (run row27686Orientation.signs 1 0x2173))).map Grid.toRows)
private def box27686_6_gram739_run0 : Option (Grid 12) := box27686_6_gram739_run0Rows.map Grid.ofRows
private theorem box27686_6_gram739_run0_eq : (box27686_6_gram735_right.bind (run row27686Orientation.signs 1 0x2173)) = box27686_6_gram739_run0 := by decide +kernel

private theorem box27686_6_gram739_run : box27686_6_gram735_right.bind (run row27686Orientation.signs 1 0x2173) = box27686_6_gram739_run0 :=
  box27686_6_gram739_run0_eq

private def box27686_6_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram739_run0 0 0 1 7 (-52125635842168) false).map Grid.toRows)
private def box27686_6_gram739_left : Option (Grid 12) := box27686_6_gram739_leftRows.map Grid.ofRows
private theorem box27686_6_gram739_left_eq : splitChild? row27686Orientation.signs box27686_6_gram739_run0 0 0 1 7 (-52125635842168) false = box27686_6_gram739_left := by decide +kernel

private def box27686_6_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram739_run0 0 0 1 7 (-52125635842168) true).map Grid.toRows)
private def box27686_6_gram739_right : Option (Grid 12) := box27686_6_gram739_rightRows.map Grid.ofRows
private theorem box27686_6_gram739_right_eq : splitChild? row27686Orientation.signs box27686_6_gram739_run0 0 0 1 7 (-52125635842168) true = box27686_6_gram739_right := by decide +kernel

private def box27686_6_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram739_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b781b571b398b198b1849174b19381939783b57387a1b7818471874198409140b398b7949174b193819397838073847187419840b398807387a18471874190318193984091408493807384718741903184a0984091408430849352738073987197314031327087a3a0739143a07275a1a471a371537143717031))).map Grid.toRows)
private def box27686_6_gram740_run0 : Option (Grid 12) := box27686_6_gram740_run0Rows.map Grid.ofRows
private theorem box27686_6_gram740_run0_eq : (box27686_6_gram739_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b781b571b398b198b1849174b19381939783b57387a1b7818471874198409140b398b7949174b193819397838073847187419840b398807387a18471874190318193984091408493807384718741903184a0984091408430849352738073987197314031327087a3a0739143a07275a1a471a371537143717031)) = box27686_6_gram740_run0 := by decide +kernel

private def box27686_6_gram740_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram740_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b781b571b398b198b1849174b19381939783b57387a1b7818471874198409140b398b7949174b193819397838073847187419840b398807387a1))).map Grid.toRows)
private def box27686_6_gram740_run32 : Option (Grid 12) := box27686_6_gram740_run32Rows.map Grid.ofRows
private theorem box27686_6_gram740_run32_eq : (box27686_6_gram740_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b781b571b398b198b1849174b19381939783b57387a1b7818471874198409140b398b7949174b193819397838073847187419840b398807387a1)) = box27686_6_gram740_run32 := by decide +kernel

private def box27686_6_gram740_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram740_run32.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_6_gram740_run64 : Option (Grid 12) := box27686_6_gram740_run64Rows.map Grid.ofRows
private theorem box27686_6_gram740_run64_eq : (box27686_6_gram740_run32.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_6_gram740_run64 := by decide +kernel

private theorem box27686_6_gram740_run : box27686_6_gram739_left.bind (run row27686Orientation.signs 65 0x52b6b573b273b753b781b571b398b198b1849174b19381939783b57387a1b7818471874198409140b398b7949174b193819397838073847187419840b398807387a18471874190318193984091408493807384718741903184a0984091408430849352738073987197314031327087a3a0739143a07275a1a471a371537143717031) = box27686_6_gram740_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x52b6b573b273b753b781b571b398b198b1849174b19381939783b57387a1b7818471874198409140b398b7949174b193819397838073847187419840b398807387a18471874190318193984091408493807384718741903184a0984091408430849352738073987197314031327087a3a0739143a07275a1a471a371537143717031 box27686_6_gram740_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x52b6b573b273b753b781b571b398b198b1849174b19381939783b57387a1b7818471874198409140b398b7949174b193819397838073847187419840b398807387a1 box27686_6_gram740_run32_eq (box27686_6_gram740_run64_eq))

def box27686_6_gram740 : Tree 12 := .close 65 0x52b6b573b273b753b781b571b398b198b1849174b19381939783b57387a1b7818471874198409140b398b7949174b193819397838073847187419840b398807387a18471874190318193984091408493807384718741903184a0984091408430849352738073987197314031327087a3a0739143a07275a1a471a371537143717031
private theorem box27686_6_gram740_checked : box27686_6_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram739_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram740_run (by decide +kernel)

private def box27686_6_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram739_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617596719731862176219840914061a58493827381732173a62184a098402130321061a584938473a27321738073a65376536352403121306320321087a352732173a0739143a072607287a175a1a3715371437170313210))).map Grid.toRows)
private def box27686_6_gram741_run0 : Option (Grid 12) := box27686_6_gram741_run0Rows.map Grid.ofRows
private theorem box27686_6_gram741_run0_eq : (box27686_6_gram739_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617596719731862176219840914061a58493827381732173a62184a098402130321061a584938473a27321738073a65376536352403121306320321087a352732173a0739143a072607287a175a1a3715371437170313210)) = box27686_6_gram741_run0 := by decide +kernel

private def box27686_6_gram741_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram741_run0.bind (run row27686Orientation.signs 16 0x826186b996b898b6617596719731862176219840914061a58493827381732173))).map Grid.toRows)
private def box27686_6_gram741_run32 : Option (Grid 12) := box27686_6_gram741_run32Rows.map Grid.ofRows
private theorem box27686_6_gram741_run32_eq : (box27686_6_gram741_run0.bind (run row27686Orientation.signs 16 0x826186b996b898b6617596719731862176219840914061a58493827381732173)) = box27686_6_gram741_run32 := by decide +kernel

private theorem box27686_6_gram741_run : box27686_6_gram739_right.bind (run row27686Orientation.signs 48 0x826186b996b898b6617596719731862176219840914061a58493827381732173a62184a098402130321061a584938473a27321738073a65376536352403121306320321087a352732173a0739143a072607287a175a1a3715371437170313210) = box27686_6_gram741_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x826186b996b898b6617596719731862176219840914061a58493827381732173a62184a098402130321061a584938473a27321738073a65376536352403121306320321087a352732173a0739143a072607287a175a1a3715371437170313210 box27686_6_gram741_run0_eq (box27686_6_gram741_run32_eq)

def box27686_6_gram741 : Tree 12 := .close 48 0x826186b996b898b6617596719731862176219840914061a58493827381732173a62184a098402130321061a584938473a27321738073a65376536352403121306320321087a352732173a0739143a072607287a175a1a3715371437170313210
private theorem box27686_6_gram741_checked : box27686_6_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram739_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram741_run (by decide +kernel)

def box27686_6_gram739 : Tree 12 := .split 1 0x2173 1 7 (-52125635842168) box27686_6_gram740 box27686_6_gram741
private theorem box27686_6_gram739_checked : box27686_6_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram735_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram739_run box27686_6_gram739_left_eq box27686_6_gram739_right_eq box27686_6_gram740_checked box27686_6_gram741_checked

def box27686_6_gram735 : Tree 12 := .split 4 0x43a775a1a471a371 3 7 (48086524654056) box27686_6_gram736 box27686_6_gram739
private theorem box27686_6_gram735_checked : box27686_6_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram734_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram735_run box27686_6_gram735_left_eq box27686_6_gram735_right_eq box27686_6_gram736_checked box27686_6_gram739_checked

private def box27686_6_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram734_right.bind (run row27686Orientation.signs 7 0x9574547143a787a175a1a471a371))).map Grid.toRows)
private def box27686_6_gram742_run0 : Option (Grid 12) := box27686_6_gram742_run0Rows.map Grid.ofRows
private theorem box27686_6_gram742_run0_eq : (box27686_6_gram734_right.bind (run row27686Orientation.signs 7 0x9574547143a787a175a1a471a371)) = box27686_6_gram742_run0 := by decide +kernel

private theorem box27686_6_gram742_run : box27686_6_gram734_right.bind (run row27686Orientation.signs 7 0x9574547143a787a175a1a471a371) = box27686_6_gram742_run0 :=
  box27686_6_gram742_run0_eq

private def box27686_6_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram742_run0 0 0 3 7 (48086524654056) false).map Grid.toRows)
private def box27686_6_gram742_left : Option (Grid 12) := box27686_6_gram742_leftRows.map Grid.ofRows
private theorem box27686_6_gram742_left_eq : splitChild? row27686Orientation.signs box27686_6_gram742_run0 0 0 3 7 (48086524654056) false = box27686_6_gram742_left := by decide +kernel

private def box27686_6_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram742_run0 0 0 3 7 (48086524654056) true).map Grid.toRows)
private def box27686_6_gram742_right : Option (Grid 12) := box27686_6_gram742_rightRows.map Grid.ofRows
private theorem box27686_6_gram742_right_eq : splitChild? row27686Orientation.signs box27686_6_gram742_run0 0 0 3 7 (48086524654056) true = box27686_6_gram742_right := by decide +kernel

private def box27686_6_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram742_left.bind (run row27686Orientation.signs 32 0x61a52173213032102173a621213032102130321061a5217376a2a6212130321061a52173a6536352914021303210a27352732173637240312130321043a787a32173a37153714371))).map Grid.toRows)
private def box27686_6_gram743_run0 : Option (Grid 12) := box27686_6_gram743_run0Rows.map Grid.ofRows
private theorem box27686_6_gram743_run0_eq : (box27686_6_gram742_left.bind (run row27686Orientation.signs 32 0x61a52173213032102173a621213032102130321061a5217376a2a6212130321061a52173a6536352914021303210a27352732173637240312130321043a787a32173a37153714371)) = box27686_6_gram743_run0 := by decide +kernel

private def box27686_6_gram743_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram743_run0.bind (run row27686Orientation.signs 4 0x61a5217321303210))).map Grid.toRows)
private def box27686_6_gram743_run32 : Option (Grid 12) := box27686_6_gram743_run32Rows.map Grid.ofRows
private theorem box27686_6_gram743_run32_eq : (box27686_6_gram743_run0.bind (run row27686Orientation.signs 4 0x61a5217321303210)) = box27686_6_gram743_run32 := by decide +kernel

private theorem box27686_6_gram743_run : box27686_6_gram742_left.bind (run row27686Orientation.signs 36 0x61a52173213032102173a621213032102130321061a5217376a2a6212130321061a52173a6536352914021303210a27352732173637240312130321043a787a32173a37153714371) = box27686_6_gram743_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x61a52173213032102173a621213032102130321061a5217376a2a6212130321061a52173a6536352914021303210a27352732173637240312130321043a787a32173a37153714371 box27686_6_gram743_run0_eq (box27686_6_gram743_run32_eq)

private def box27686_6_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram743_run32 0 0 1 7 (-52125635842168) false).map Grid.toRows)
private def box27686_6_gram743_left : Option (Grid 12) := box27686_6_gram743_leftRows.map Grid.ofRows
private theorem box27686_6_gram743_left_eq : splitChild? row27686Orientation.signs box27686_6_gram743_run32 0 0 1 7 (-52125635842168) false = box27686_6_gram743_left := by decide +kernel

private def box27686_6_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram743_run32 0 0 1 7 (-52125635842168) true).map Grid.toRows)
private def box27686_6_gram743_right : Option (Grid 12) := box27686_6_gram743_rightRows.map Grid.ofRows
private theorem box27686_6_gram743_right_eq : splitChild? row27686Orientation.signs box27686_6_gram743_run32 0 0 1 7 (-52125635842168) true = box27686_6_gram743_right := by decide +kernel

private def box27686_6_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram743_left.bind (run row27686Orientation.signs 32 0x7196917661a597a396a3a983a6736173a6537653a3827632637182617621321086b963b9b39898b661a5a2738273217396719741a62186217621a94098409140321086b984a798b661a5a273827321738732809196718261974197319031a6218621762198409140321086b998b661a5a273827321739671a0519741504197319031a6218621762198409140321061a5a2738273217380739143904354717051504150314031a621321084a743a787a3a2732173a07275a1a471a3715371437170313210))).map Grid.toRows)
private def box27686_6_gram744_run0 : Option (Grid 12) := box27686_6_gram744_run0Rows.map Grid.ofRows
private theorem box27686_6_gram744_run0_eq : (box27686_6_gram743_left.bind (run row27686Orientation.signs 32 0x7196917661a597a396a3a983a6736173a6537653a3827632637182617621321086b963b9b39898b661a5a2738273217396719741a62186217621a94098409140321086b984a798b661a5a273827321738732809196718261974197319031a6218621762198409140321086b998b661a5a273827321739671a0519741504197319031a6218621762198409140321061a5a2738273217380739143904354717051504150314031a621321084a743a787a3a2732173a07275a1a471a3715371437170313210)) = box27686_6_gram744_run0 := by decide +kernel

private def box27686_6_gram744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram744_run0.bind (run row27686Orientation.signs 32 0x7196917661a597a396a3a983a6736173a6537653a3827632637182617621321086b963b9b39898b661a5a2738273217396719741a62186217621a94098409140321086b984a798b661a5a273827321738732809196718261974197319031a6218621762198409140321086b998b661a5a273827321739671a0519741504197319031a621))).map Grid.toRows)
private def box27686_6_gram744_run32 : Option (Grid 12) := box27686_6_gram744_run32Rows.map Grid.ofRows
private theorem box27686_6_gram744_run32_eq : (box27686_6_gram744_run0.bind (run row27686Orientation.signs 32 0x7196917661a597a396a3a983a6736173a6537653a3827632637182617621321086b963b9b39898b661a5a2738273217396719741a62186217621a94098409140321086b984a798b661a5a273827321738732809196718261974197319031a6218621762198409140321086b998b661a5a273827321739671a0519741504197319031a621)) = box27686_6_gram744_run32 := by decide +kernel

private def box27686_6_gram744_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram744_run32.bind (run row27686Orientation.signs 32 0x7196917661a597a396a3a983a6736173a6537653a3827632637182617621321086b963b9b39898b661a5a2738273217396719741a62186217621a94098409140321086b9))).map Grid.toRows)
private def box27686_6_gram744_run64 : Option (Grid 12) := box27686_6_gram744_run64Rows.map Grid.ofRows
private theorem box27686_6_gram744_run64_eq : (box27686_6_gram744_run32.bind (run row27686Orientation.signs 32 0x7196917661a597a396a3a983a6736173a6537653a3827632637182617621321086b963b9b39898b661a5a2738273217396719741a62186217621a94098409140321086b9)) = box27686_6_gram744_run64 := by decide +kernel

private def box27686_6_gram744_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram744_run64.bind (run row27686Orientation.signs 2 0x71969176))).map Grid.toRows)
private def box27686_6_gram744_run96 : Option (Grid 12) := box27686_6_gram744_run96Rows.map Grid.ofRows
private theorem box27686_6_gram744_run96_eq : (box27686_6_gram744_run64.bind (run row27686Orientation.signs 2 0x71969176)) = box27686_6_gram744_run96 := by decide +kernel

private theorem box27686_6_gram744_run : box27686_6_gram743_left.bind (run row27686Orientation.signs 98 0x7196917661a597a396a3a983a6736173a6537653a3827632637182617621321086b963b9b39898b661a5a2738273217396719741a62186217621a94098409140321086b984a798b661a5a273827321738732809196718261974197319031a6218621762198409140321086b998b661a5a273827321739671a0519741504197319031a6218621762198409140321061a5a2738273217380739143904354717051504150314031a621321084a743a787a3a2732173a07275a1a471a3715371437170313210) = box27686_6_gram744_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0x7196917661a597a396a3a983a6736173a6537653a3827632637182617621321086b963b9b39898b661a5a2738273217396719741a62186217621a94098409140321086b984a798b661a5a273827321738732809196718261974197319031a6218621762198409140321086b998b661a5a273827321739671a0519741504197319031a6218621762198409140321061a5a2738273217380739143904354717051504150314031a621321084a743a787a3a2732173a07275a1a471a3715371437170313210 box27686_6_gram744_run0_eq (run_from_eq row27686Orientation.signs 32 34 0x7196917661a597a396a3a983a6736173a6537653a3827632637182617621321086b963b9b39898b661a5a2738273217396719741a62186217621a94098409140321086b984a798b661a5a273827321738732809196718261974197319031a6218621762198409140321086b998b661a5a273827321739671a0519741504197319031a621 box27686_6_gram744_run32_eq (run_from_eq row27686Orientation.signs 32 2 0x7196917661a597a396a3a983a6736173a6537653a3827632637182617621321086b963b9b39898b661a5a2738273217396719741a62186217621a94098409140321086b9 box27686_6_gram744_run64_eq (box27686_6_gram744_run96_eq)))

def box27686_6_gram744 : Tree 12 := .close 98 0x7196917661a597a396a3a983a6736173a6537653a3827632637182617621321086b963b9b39898b661a5a2738273217396719741a62186217621a94098409140321086b984a798b661a5a273827321738732809196718261974197319031a6218621762198409140321086b998b661a5a273827321739671a0519741504197319031a6218621762198409140321061a5a2738273217380739143904354717051504150314031a621321084a743a787a3a2732173a07275a1a471a3715371437170313210
private theorem box27686_6_gram744_checked : box27686_6_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram743_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram744_run (by decide +kernel)

private def box27686_6_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram743_right.bind (run row27686Orientation.signs 32 0xa273a263a653a382a63263718261321086b963b9b39898b661759853967197318621762191402130321086b998b6617575a38573a2738273217398539543967186719571547153718261973140318621762121303210617587a375a3857382732173914387a175a1a371537143717621))).map Grid.toRows)
private def box27686_6_gram745_run0 : Option (Grid 12) := box27686_6_gram745_run0Rows.map Grid.ofRows
private theorem box27686_6_gram745_run0_eq : (box27686_6_gram743_right.bind (run row27686Orientation.signs 32 0xa273a263a653a382a63263718261321086b963b9b39898b661759853967197318621762191402130321086b998b6617575a38573a2738273217398539543967186719571547153718261973140318621762121303210617587a375a3857382732173914387a175a1a371537143717621)) = box27686_6_gram745_run0 := by decide +kernel

private def box27686_6_gram745_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram745_run0.bind (run row27686Orientation.signs 24 0xa273a263a653a382a63263718261321086b963b9b39898b661759853967197318621762191402130321086b998b66175))).map Grid.toRows)
private def box27686_6_gram745_run32 : Option (Grid 12) := box27686_6_gram745_run32Rows.map Grid.ofRows
private theorem box27686_6_gram745_run32_eq : (box27686_6_gram745_run0.bind (run row27686Orientation.signs 24 0xa273a263a653a382a63263718261321086b963b9b39898b661759853967197318621762191402130321086b998b66175)) = box27686_6_gram745_run32 := by decide +kernel

private theorem box27686_6_gram745_run : box27686_6_gram743_right.bind (run row27686Orientation.signs 56 0xa273a263a653a382a63263718261321086b963b9b39898b661759853967197318621762191402130321086b998b6617575a38573a2738273217398539543967186719571547153718261973140318621762121303210617587a375a3857382732173914387a175a1a371537143717621) = box27686_6_gram745_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xa273a263a653a382a63263718261321086b963b9b39898b661759853967197318621762191402130321086b998b6617575a38573a2738273217398539543967186719571547153718261973140318621762121303210617587a375a3857382732173914387a175a1a371537143717621 box27686_6_gram745_run0_eq (box27686_6_gram745_run32_eq)

def box27686_6_gram745 : Tree 12 := .close 56 0xa273a263a653a382a63263718261321086b963b9b39898b661759853967197318621762191402130321086b998b6617575a38573a2738273217398539543967186719571547153718261973140318621762121303210617587a375a3857382732173914387a175a1a371537143717621
private theorem box27686_6_gram745_checked : box27686_6_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram743_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram745_run (by decide +kernel)

def box27686_6_gram743 : Tree 12 := .split 36 0x61a52173213032102173a621213032102130321061a5217376a2a6212130321061a52173a6536352914021303210a27352732173637240312130321043a787a32173a37153714371 1 7 (-52125635842168) box27686_6_gram744 box27686_6_gram745
private theorem box27686_6_gram743_checked : box27686_6_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram742_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram743_run box27686_6_gram743_left_eq box27686_6_gram743_right_eq box27686_6_gram744_checked box27686_6_gram745_checked

private def box27686_6_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram742_right.bind (run row27686Orientation.signs 1 0x2173))).map Grid.toRows)
private def box27686_6_gram746_run0 : Option (Grid 12) := box27686_6_gram746_run0Rows.map Grid.ofRows
private theorem box27686_6_gram746_run0_eq : (box27686_6_gram742_right.bind (run row27686Orientation.signs 1 0x2173)) = box27686_6_gram746_run0 := by decide +kernel

private theorem box27686_6_gram746_run : box27686_6_gram742_right.bind (run row27686Orientation.signs 1 0x2173) = box27686_6_gram746_run0 :=
  box27686_6_gram746_run0_eq

private def box27686_6_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram746_run0 0 0 1 7 (-52125635842168) false).map Grid.toRows)
private def box27686_6_gram746_left : Option (Grid 12) := box27686_6_gram746_leftRows.map Grid.ofRows
private theorem box27686_6_gram746_left_eq : splitChild? row27686Orientation.signs box27686_6_gram746_run0 0 0 1 7 (-52125635842168) false = box27686_6_gram746_left := by decide +kernel

private def box27686_6_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram746_run0 0 0 1 7 (-52125635842168) true).map Grid.toRows)
private def box27686_6_gram746_right : Option (Grid 12) := box27686_6_gram746_rightRows.map Grid.ofRows
private theorem box27686_6_gram746_right_eq : splitChild? row27686Orientation.signs box27686_6_gram746_run0 0 0 1 7 (-52125635842168) true = box27686_6_gram746_right := by decide +kernel

private def box27686_6_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram746_left.bind (run row27686Orientation.signs 32 0x86b998b69671862161a5a621762161a5a27382732173a62132a061a5a273a62132a061a5a2732173a65376536352a05197419731903150319840914052738073914390436372537150414031327084a743a787a3a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_6_gram747_run0 : Option (Grid 12) := box27686_6_gram747_run0Rows.map Grid.ofRows
private theorem box27686_6_gram747_run0_eq : (box27686_6_gram746_left.bind (run row27686Orientation.signs 32 0x86b998b69671862161a5a621762161a5a27382732173a62132a061a5a273a62132a061a5a2732173a65376536352a05197419731903150319840914052738073914390436372537150414031327084a743a787a3a07275a1a471a37143717031)) = box27686_6_gram747_run0 := by decide +kernel

private def box27686_6_gram747_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram747_run0.bind (run row27686Orientation.signs 16 0x86b998b69671862161a5a621762161a5a27382732173a62132a061a5a273a621))).map Grid.toRows)
private def box27686_6_gram747_run32 : Option (Grid 12) := box27686_6_gram747_run32Rows.map Grid.ofRows
private theorem box27686_6_gram747_run32_eq : (box27686_6_gram747_run0.bind (run row27686Orientation.signs 16 0x86b998b69671862161a5a621762161a5a27382732173a62132a061a5a273a621)) = box27686_6_gram747_run32 := by decide +kernel

private theorem box27686_6_gram747_run : box27686_6_gram746_left.bind (run row27686Orientation.signs 48 0x86b998b69671862161a5a621762161a5a27382732173a62132a061a5a273a62132a061a5a2732173a65376536352a05197419731903150319840914052738073914390436372537150414031327084a743a787a3a07275a1a471a37143717031) = box27686_6_gram747_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x86b998b69671862161a5a621762161a5a27382732173a62132a061a5a273a62132a061a5a2732173a65376536352a05197419731903150319840914052738073914390436372537150414031327084a743a787a3a07275a1a471a37143717031 box27686_6_gram747_run0_eq (box27686_6_gram747_run32_eq)

private def box27686_6_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram747_run32 0 0 1 10 (146251957670235) false).map Grid.toRows)
private def box27686_6_gram747_left : Option (Grid 12) := box27686_6_gram747_leftRows.map Grid.ofRows
private theorem box27686_6_gram747_left_eq : splitChild? row27686Orientation.signs box27686_6_gram747_run32 0 0 1 10 (146251957670235) false = box27686_6_gram747_left := by decide +kernel

private def box27686_6_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram747_run32 0 0 1 10 (146251957670235) true).map Grid.toRows)
private def box27686_6_gram747_right : Option (Grid 12) := box27686_6_gram747_rightRows.map Grid.ofRows
private theorem box27686_6_gram747_right_eq : splitChild? row27686Orientation.signs box27686_6_gram747_run32 0 0 1 10 (146251957670235) true = box27686_6_gram747_right := by decide +kernel

private def box27686_6_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram747_left.bind (run row27686Orientation.signs 12 0x409898b6807396718671847184a761a587a3a471a371a621))).map Grid.toRows)
private def box27686_6_gram748_run0 : Option (Grid 12) := box27686_6_gram748_run0Rows.map Grid.ofRows
private theorem box27686_6_gram748_run0_eq : (box27686_6_gram747_left.bind (run row27686Orientation.signs 12 0x409898b6807396718671847184a761a587a3a471a371a621)) = box27686_6_gram748_run0 := by decide +kernel

private theorem box27686_6_gram748_run : box27686_6_gram747_left.bind (run row27686Orientation.signs 12 0x409898b6807396718671847184a761a587a3a471a371a621) = box27686_6_gram748_run0 :=
  box27686_6_gram748_run0_eq

def box27686_6_gram748 : Tree 12 := .close 12 0x409898b6807396718671847184a761a587a3a471a371a621
private theorem box27686_6_gram748_checked : box27686_6_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram747_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram748_run (by decide +kernel)

private def box27686_6_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram747_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382826132a086b921a798b661a587a3a273827321739671a651a0519741a34150419731a621862132a09840914086b984a798b6617587a3a273807387a175a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_6_gram749_run0 : Option (Grid 12) := box27686_6_gram749_run0Rows.map Grid.ofRows
private theorem box27686_6_gram749_run0_eq : (box27686_6_gram747_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382826132a086b921a798b661a587a3a273827321739671a651a0519741a34150419731a621862132a09840914086b984a798b6617587a3a273807387a175a154a182a1a471a371a051)) = box27686_6_gram749_run0 := by decide +kernel

private def box27686_6_gram749_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram749_run0.bind (run row27686Orientation.signs 8 0xa283a2738273a382826132a086b921a7))).map Grid.toRows)
private def box27686_6_gram749_run32 : Option (Grid 12) := box27686_6_gram749_run32Rows.map Grid.ofRows
private theorem box27686_6_gram749_run32_eq : (box27686_6_gram749_run0.bind (run row27686Orientation.signs 8 0xa283a2738273a382826132a086b921a7)) = box27686_6_gram749_run32 := by decide +kernel

private theorem box27686_6_gram749_run : box27686_6_gram747_right.bind (run row27686Orientation.signs 40 0xa283a2738273a382826132a086b921a798b661a587a3a273827321739671a651a0519741a34150419731a621862132a09840914086b984a798b6617587a3a273807387a175a154a182a1a471a371a051) = box27686_6_gram749_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa283a2738273a382826132a086b921a798b661a587a3a273827321739671a651a0519741a34150419731a621862132a09840914086b984a798b6617587a3a273807387a175a154a182a1a471a371a051 box27686_6_gram749_run0_eq (box27686_6_gram749_run32_eq)

def box27686_6_gram749 : Tree 12 := .close 40 0xa283a2738273a382826132a086b921a798b661a587a3a273827321739671a651a0519741a34150419731a621862132a09840914086b984a798b6617587a3a273807387a175a154a182a1a471a371a051
private theorem box27686_6_gram749_checked : box27686_6_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram747_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram749_run (by decide +kernel)

def box27686_6_gram747 : Tree 12 := .split 48 0x86b998b69671862161a5a621762161a5a27382732173a62132a061a5a273a62132a061a5a2732173a65376536352a05197419731903150319840914052738073914390436372537150414031327084a743a787a3a07275a1a471a37143717031 1 10 (146251957670235) box27686_6_gram748 box27686_6_gram749
private theorem box27686_6_gram747_checked : box27686_6_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram746_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram747_run box27686_6_gram747_left_eq box27686_6_gram747_right_eq box27686_6_gram748_checked box27686_6_gram749_checked

private def box27686_6_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram746_right.bind (run row27686Orientation.signs 32 0x7032326132a063b9b39898b661a5a6738673a3827632967163718261984086b963b9b39884a798b6617587a380739853873276328091967182618621762186b963b9b39898b661a58573a273827321739853a3728732a6719671637182618621762132a086b998b661a587a38573a27382732173a0739853a372a6719671826197318621762132a09140617587a38573a27382732173a073a372826190318621762132a0617587a3a27382732173a073a372762132a0914061a587a3a2732173a073a37270515041a62132a061a5a2732173a073a65376539543635295715471537170519731403132a06320a2735273a07350739143a072607287a175a1a471a3715371437170313210))).map Grid.toRows)
private def box27686_6_gram750_run0 : Option (Grid 12) := box27686_6_gram750_run0Rows.map Grid.ofRows
private theorem box27686_6_gram750_run0_eq : (box27686_6_gram746_right.bind (run row27686Orientation.signs 32 0x7032326132a063b9b39898b661a5a6738673a3827632967163718261984086b963b9b39884a798b6617587a380739853873276328091967182618621762186b963b9b39898b661a58573a273827321739853a3728732a6719671637182618621762132a086b998b661a587a38573a27382732173a0739853a372a6719671826197318621762132a09140617587a38573a27382732173a073a372826190318621762132a0617587a3a27382732173a073a372762132a0914061a587a3a2732173a073a37270515041a62132a061a5a2732173a073a65376539543635295715471537170519731403132a06320a2735273a07350739143a072607287a175a1a471a3715371437170313210)) = box27686_6_gram750_run0 := by decide +kernel

private def box27686_6_gram750_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram750_run0.bind (run row27686Orientation.signs 32 0x7032326132a063b9b39898b661a5a6738673a3827632967163718261984086b963b9b39884a798b6617587a380739853873276328091967182618621762186b963b9b39898b661a58573a273827321739853a3728732a6719671637182618621762132a086b998b661a587a38573a27382732173a0739853a372a6719671826197318621762132a09140617587a38573a27382732173a073a372826190318621762132a0617587a3a27382732173a073a372762132a0914061a587a3a2732173a073a37270515041a621))).map Grid.toRows)
private def box27686_6_gram750_run32 : Option (Grid 12) := box27686_6_gram750_run32Rows.map Grid.ofRows
private theorem box27686_6_gram750_run32_eq : (box27686_6_gram750_run0.bind (run row27686Orientation.signs 32 0x7032326132a063b9b39898b661a5a6738673a3827632967163718261984086b963b9b39884a798b6617587a380739853873276328091967182618621762186b963b9b39898b661a58573a273827321739853a3728732a6719671637182618621762132a086b998b661a587a38573a27382732173a0739853a372a6719671826197318621762132a09140617587a38573a27382732173a073a372826190318621762132a0617587a3a27382732173a073a372762132a0914061a587a3a2732173a073a37270515041a621)) = box27686_6_gram750_run32 := by decide +kernel

private def box27686_6_gram750_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram750_run32.bind (run row27686Orientation.signs 32 0x7032326132a063b9b39898b661a5a6738673a3827632967163718261984086b963b9b39884a798b6617587a380739853873276328091967182618621762186b963b9b39898b661a58573a273827321739853a3728732a6719671637182618621762132a086b998b661a587a38573a27382732173a0739853a372a6719671826197318621762132a09140))).map Grid.toRows)
private def box27686_6_gram750_run64 : Option (Grid 12) := box27686_6_gram750_run64Rows.map Grid.ofRows
private theorem box27686_6_gram750_run64_eq : (box27686_6_gram750_run32.bind (run row27686Orientation.signs 32 0x7032326132a063b9b39898b661a5a6738673a3827632967163718261984086b963b9b39884a798b6617587a380739853873276328091967182618621762186b963b9b39898b661a58573a273827321739853a3728732a6719671637182618621762132a086b998b661a587a38573a27382732173a0739853a372a6719671826197318621762132a09140)) = box27686_6_gram750_run64 := by decide +kernel

private def box27686_6_gram750_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram750_run64.bind (run row27686Orientation.signs 32 0x7032326132a063b9b39898b661a5a6738673a3827632967163718261984086b963b9b39884a798b6617587a380739853873276328091967182618621762186b963b9b39898b661a58573))).map Grid.toRows)
private def box27686_6_gram750_run96 : Option (Grid 12) := box27686_6_gram750_run96Rows.map Grid.ofRows
private theorem box27686_6_gram750_run96_eq : (box27686_6_gram750_run64.bind (run row27686Orientation.signs 32 0x7032326132a063b9b39898b661a5a6738673a3827632967163718261984086b963b9b39884a798b6617587a380739853873276328091967182618621762186b963b9b39898b661a58573)) = box27686_6_gram750_run96 := by decide +kernel

private def box27686_6_gram750_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram750_run96.bind (run row27686Orientation.signs 5 0x7032326132a063b9b398))).map Grid.toRows)
private def box27686_6_gram750_run128 : Option (Grid 12) := box27686_6_gram750_run128Rows.map Grid.ofRows
private theorem box27686_6_gram750_run128_eq : (box27686_6_gram750_run96.bind (run row27686Orientation.signs 5 0x7032326132a063b9b398)) = box27686_6_gram750_run128 := by decide +kernel

private theorem box27686_6_gram750_run : box27686_6_gram746_right.bind (run row27686Orientation.signs 133 0x7032326132a063b9b39898b661a5a6738673a3827632967163718261984086b963b9b39884a798b6617587a380739853873276328091967182618621762186b963b9b39898b661a58573a273827321739853a3728732a6719671637182618621762132a086b998b661a587a38573a27382732173a0739853a372a6719671826197318621762132a09140617587a38573a27382732173a073a372826190318621762132a0617587a3a27382732173a073a372762132a0914061a587a3a2732173a073a37270515041a62132a061a5a2732173a073a65376539543635295715471537170519731403132a06320a2735273a07350739143a072607287a175a1a471a3715371437170313210) = box27686_6_gram750_run128 :=
  run_from_eq row27686Orientation.signs 32 101 0x7032326132a063b9b39898b661a5a6738673a3827632967163718261984086b963b9b39884a798b6617587a380739853873276328091967182618621762186b963b9b39898b661a58573a273827321739853a3728732a6719671637182618621762132a086b998b661a587a38573a27382732173a0739853a372a6719671826197318621762132a09140617587a38573a27382732173a073a372826190318621762132a0617587a3a27382732173a073a372762132a0914061a587a3a2732173a073a37270515041a62132a061a5a2732173a073a65376539543635295715471537170519731403132a06320a2735273a07350739143a072607287a175a1a471a3715371437170313210 box27686_6_gram750_run0_eq (run_from_eq row27686Orientation.signs 32 69 0x7032326132a063b9b39898b661a5a6738673a3827632967163718261984086b963b9b39884a798b6617587a380739853873276328091967182618621762186b963b9b39898b661a58573a273827321739853a3728732a6719671637182618621762132a086b998b661a587a38573a27382732173a0739853a372a6719671826197318621762132a09140617587a38573a27382732173a073a372826190318621762132a0617587a3a27382732173a073a372762132a0914061a587a3a2732173a073a37270515041a621 box27686_6_gram750_run32_eq (run_from_eq row27686Orientation.signs 32 37 0x7032326132a063b9b39898b661a5a6738673a3827632967163718261984086b963b9b39884a798b6617587a380739853873276328091967182618621762186b963b9b39898b661a58573a273827321739853a3728732a6719671637182618621762132a086b998b661a587a38573a27382732173a0739853a372a6719671826197318621762132a09140 box27686_6_gram750_run64_eq (run_from_eq row27686Orientation.signs 32 5 0x7032326132a063b9b39898b661a5a6738673a3827632967163718261984086b963b9b39884a798b6617587a380739853873276328091967182618621762186b963b9b39898b661a58573 box27686_6_gram750_run96_eq (box27686_6_gram750_run128_eq))))

def box27686_6_gram750 : Tree 12 := .close 133 0x7032326132a063b9b39898b661a5a6738673a3827632967163718261984086b963b9b39884a798b6617587a380739853873276328091967182618621762186b963b9b39898b661a58573a273827321739853a3728732a6719671637182618621762132a086b998b661a587a38573a27382732173a0739853a372a6719671826197318621762132a09140617587a38573a27382732173a073a372826190318621762132a0617587a3a27382732173a073a372762132a0914061a587a3a2732173a073a37270515041a62132a061a5a2732173a073a65376539543635295715471537170519731403132a06320a2735273a07350739143a072607287a175a1a471a3715371437170313210
private theorem box27686_6_gram750_checked : box27686_6_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram746_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram750_run (by decide +kernel)

def box27686_6_gram746 : Tree 12 := .split 1 0x2173 1 7 (-52125635842168) box27686_6_gram747 box27686_6_gram750
private theorem box27686_6_gram746_checked : box27686_6_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram742_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram746_run box27686_6_gram746_left_eq box27686_6_gram746_right_eq box27686_6_gram747_checked box27686_6_gram750_checked

def box27686_6_gram742 : Tree 12 := .split 7 0x9574547143a787a175a1a471a371 3 7 (48086524654056) box27686_6_gram743 box27686_6_gram746
private theorem box27686_6_gram742_checked : box27686_6_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram734_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram742_run box27686_6_gram742_left_eq box27686_6_gram742_right_eq box27686_6_gram743_checked box27686_6_gram746_checked

def box27686_6_gram734 : Tree 12 := .split 4 0x2130321021733210 1 10 (134486167441727) box27686_6_gram735 box27686_6_gram742
theorem box27686_6_gram734_checked : box27686_6_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram733_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram734_run box27686_6_gram734_left_eq box27686_6_gram734_right_eq box27686_6_gram735_checked box27686_6_gram742_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
