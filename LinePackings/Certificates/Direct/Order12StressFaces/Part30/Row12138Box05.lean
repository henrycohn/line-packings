module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12138 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12138_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12138Pattern row12138Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box12138_5_start : Option (Grid 12) := box12138_5_startRows.map Grid.ofRows
private theorem box12138_5_start_eq : (some (angleStart row12138Pattern row12138Cuts (207112806300908, 207482242207841))) = box12138_5_start := by decide +kernel

private def box12138_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_5_start.bind (run row12138Orientation.signs 32 0x90414031213043103210219772b6b27692714031213043103210219772b6b2769271403121303210219772b6b276439192712130321096a764a761a7649772b6b2a686b592b5b194a974a1749174b173))).map Grid.toRows)
private def box12138_5_gram0_run0 : Option (Grid 12) := box12138_5_gram0_run0Rows.map Grid.ofRows
private theorem box12138_5_gram0_run0_eq : (box12138_5_start.bind (run row12138Orientation.signs 32 0x90414031213043103210219772b6b27692714031213043103210219772b6b2769271403121303210219772b6b276439192712130321096a764a761a7649772b6b2a686b592b5b194a974a1749174b173)) = box12138_5_gram0_run0 := by decide +kernel

private def box12138_5_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_5_gram0_run0.bind (run row12138Orientation.signs 8 0x90414031213043103210219772b6b276))).map Grid.toRows)
private def box12138_5_gram0_run32 : Option (Grid 12) := box12138_5_gram0_run32Rows.map Grid.ofRows
private theorem box12138_5_gram0_run32_eq : (box12138_5_gram0_run0.bind (run row12138Orientation.signs 8 0x90414031213043103210219772b6b276)) = box12138_5_gram0_run32 := by decide +kernel

private theorem box12138_5_gram0_run : box12138_5_start.bind (run row12138Orientation.signs 40 0x90414031213043103210219772b6b27692714031213043103210219772b6b2769271403121303210219772b6b276439192712130321096a764a761a7649772b6b2a686b592b5b194a974a1749174b173) = box12138_5_gram0_run32 :=
  run_from_eq row12138Orientation.signs 32 8 0x90414031213043103210219772b6b27692714031213043103210219772b6b2769271403121303210219772b6b276439192712130321096a764a761a7649772b6b2a686b592b5b194a974a1749174b173 box12138_5_gram0_run0_eq (box12138_5_gram0_run32_eq)

private def box12138_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_5_gram0_run32 0 0 8 10 (-113674866818392) false).map Grid.toRows)
private def box12138_5_gram0_left : Option (Grid 12) := box12138_5_gram0_leftRows.map Grid.ofRows
private theorem box12138_5_gram0_left_eq : splitChild? row12138Orientation.signs box12138_5_gram0_run32 0 0 8 10 (-113674866818392) false = box12138_5_gram0_left := by decide +kernel

private def box12138_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_5_gram0_run32 0 0 8 10 (-113674866818392) true).map Grid.toRows)
private def box12138_5_gram0_right : Option (Grid 12) := box12138_5_gram0_rightRows.map Grid.ofRows
private theorem box12138_5_gram0_right_eq : splitChild? row12138Orientation.signs box12138_5_gram0_run32 0 0 8 10 (-113674866818392) true = box12138_5_gram0_right := by decide +kernel

private def box12138_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_5_gram0_left.bind (run row12138Orientation.signs 32 0x648186718471876187418641612064a861b7219784a6b176b1a4819460848674a8649271874140318640213061a961a7a197a9b684a686a481949671864061204310321086ba64bab4a861a7a19784a6a98584909580))).map Grid.toRows)
private def box12138_5_gram1_run0 : Option (Grid 12) := box12138_5_gram1_run0Rows.map Grid.ofRows
private theorem box12138_5_gram1_run0_eq : (box12138_5_gram0_left.bind (run row12138Orientation.signs 32 0x648186718471876187418641612064a861b7219784a6b176b1a4819460848674a8649271874140318640213061a961a7a197a9b684a686a481949671864061204310321086ba64bab4a861a7a19784a6a98584909580)) = box12138_5_gram1_run0 := by decide +kernel

private def box12138_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_5_gram1_run0.bind (run row12138Orientation.signs 11 0x648186718471876187418641612064a861b7219784a6))).map Grid.toRows)
private def box12138_5_gram1_run32 : Option (Grid 12) := box12138_5_gram1_run32Rows.map Grid.ofRows
private theorem box12138_5_gram1_run32_eq : (box12138_5_gram1_run0.bind (run row12138Orientation.signs 11 0x648186718471876187418641612064a861b7219784a6)) = box12138_5_gram1_run32 := by decide +kernel

private theorem box12138_5_gram1_run : box12138_5_gram0_left.bind (run row12138Orientation.signs 43 0x648186718471876187418641612064a861b7219784a6b176b1a4819460848674a8649271874140318640213061a961a7a197a9b684a686a481949671864061204310321086ba64bab4a861a7a19784a6a98584909580) = box12138_5_gram1_run32 :=
  run_from_eq row12138Orientation.signs 32 11 0x648186718471876187418641612064a861b7219784a6b176b1a4819460848674a8649271874140318640213061a961a7a197a9b684a686a481949671864061204310321086ba64bab4a861a7a19784a6a98584909580 box12138_5_gram1_run0_eq (box12138_5_gram1_run32_eq)

def box12138_5_gram1 : Tree 12 := .close 43 0x648186718471876187418641612064a861b7219784a6b176b1a4819460848674a8649271874140318640213061a961a7a197a9b684a686a481949671864061204310321086ba64bab4a861a7a19784a6a98584909580
private theorem box12138_5_gram1_checked : box12138_5_gram1.checkToFrom row12138Orientation.signs (fun _ => false) box12138_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box12138_5_gram1_run (by decide +kernel)

private def box12138_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_5_gram0_right.bind (run row12138Orientation.signs 26 0x2130321042972197a074927140318490958021304310321064979671904140312130612043103210219792714031213043103210))).map Grid.toRows)
private def box12138_5_gram2_run0 : Option (Grid 12) := box12138_5_gram2_run0Rows.map Grid.ofRows
private theorem box12138_5_gram2_run0_eq : (box12138_5_gram0_right.bind (run row12138Orientation.signs 26 0x2130321042972197a074927140318490958021304310321064979671904140312130612043103210219792714031213043103210)) = box12138_5_gram2_run0 := by decide +kernel

private theorem box12138_5_gram2_run : box12138_5_gram0_right.bind (run row12138Orientation.signs 26 0x2130321042972197a074927140318490958021304310321064979671904140312130612043103210219792714031213043103210) = box12138_5_gram2_run0 :=
  box12138_5_gram2_run0_eq

private def box12138_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_5_gram2_run0 0 0 8 11 (-111935901722341) false).map Grid.toRows)
private def box12138_5_gram2_left : Option (Grid 12) := box12138_5_gram2_leftRows.map Grid.ofRows
private theorem box12138_5_gram2_left_eq : splitChild? row12138Orientation.signs box12138_5_gram2_run0 0 0 8 11 (-111935901722341) false = box12138_5_gram2_left := by decide +kernel

private def box12138_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_5_gram2_run0 0 0 8 11 (-111935901722341) true).map Grid.toRows)
private def box12138_5_gram2_right : Option (Grid 12) := box12138_5_gram2_rightRows.map Grid.ofRows
private theorem box12138_5_gram2_right_eq : splitChild? row12138Orientation.signs box12138_5_gram2_run0 0 0 8 11 (-111935901722341) true = box12138_5_gram2_right := by decide +kernel

private def box12138_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_5_gram2_left.bind (run row12138Orientation.signs 1 0xb598))).map Grid.toRows)
private def box12138_5_gram3_run0 : Option (Grid 12) := box12138_5_gram3_run0Rows.map Grid.ofRows
private theorem box12138_5_gram3_run0_eq : (box12138_5_gram2_left.bind (run row12138Orientation.signs 1 0xb598)) = box12138_5_gram3_run0 := by decide +kernel

private theorem box12138_5_gram3_run : box12138_5_gram2_left.bind (run row12138Orientation.signs 1 0xb598) = box12138_5_gram3_run0 :=
  box12138_5_gram3_run0_eq

def box12138_5_gram3 : Tree 12 := .close 1 0xb598
private theorem box12138_5_gram3_checked : box12138_5_gram3.checkToFrom row12138Orientation.signs (fun _ => false) box12138_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box12138_5_gram3_run (by decide +kernel)

private theorem box12138_5_gram4_run : box12138_5_gram2_right.bind (run row12138Orientation.signs 0 0x0) = box12138_5_gram2_right :=
  run_from_zero row12138Orientation.signs 0 box12138_5_gram2_right

private def box12138_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_5_gram2_right 0 0 8 10 (-68496136840153) false).map Grid.toRows)
private def box12138_5_gram4_left : Option (Grid 12) := box12138_5_gram4_leftRows.map Grid.ofRows
private theorem box12138_5_gram4_left_eq : splitChild? row12138Orientation.signs box12138_5_gram2_right 0 0 8 10 (-68496136840153) false = box12138_5_gram4_left := by decide +kernel

private def box12138_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_5_gram2_right 0 0 8 10 (-68496136840153) true).map Grid.toRows)
private def box12138_5_gram4_right : Option (Grid 12) := box12138_5_gram4_rightRows.map Grid.ofRows
private theorem box12138_5_gram4_right_eq : splitChild? row12138Orientation.signs box12138_5_gram2_right 0 0 8 10 (-68496136840153) true = box12138_5_gram4_right := by decide +kernel

private def box12138_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_5_gram4_left.bind (run row12138Orientation.signs 3 0x819484a686ba))).map Grid.toRows)
private def box12138_5_gram5_run0 : Option (Grid 12) := box12138_5_gram5_run0Rows.map Grid.ofRows
private theorem box12138_5_gram5_run0_eq : (box12138_5_gram4_left.bind (run row12138Orientation.signs 3 0x819484a686ba)) = box12138_5_gram5_run0 := by decide +kernel

private theorem box12138_5_gram5_run : box12138_5_gram4_left.bind (run row12138Orientation.signs 3 0x819484a686ba) = box12138_5_gram5_run0 :=
  box12138_5_gram5_run0_eq

private def box12138_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_5_gram5_run0 0 0 8 11 (-67626654292128) false).map Grid.toRows)
private def box12138_5_gram5_left : Option (Grid 12) := box12138_5_gram5_leftRows.map Grid.ofRows
private theorem box12138_5_gram5_left_eq : splitChild? row12138Orientation.signs box12138_5_gram5_run0 0 0 8 11 (-67626654292128) false = box12138_5_gram5_left := by decide +kernel

private def box12138_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_5_gram5_run0 0 0 8 11 (-67626654292128) true).map Grid.toRows)
private def box12138_5_gram5_right : Option (Grid 12) := box12138_5_gram5_rightRows.map Grid.ofRows
private theorem box12138_5_gram5_right_eq : splitChild? row12138Orientation.signs box12138_5_gram5_run0 0 0 8 11 (-67626654292128) true = box12138_5_gram5_right := by decide +kernel

private def box12138_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_5_gram5_left.bind (run row12138Orientation.signs 8 0x91848174849187ba84b981b9b4a8b198))).map Grid.toRows)
private def box12138_5_gram6_run0 : Option (Grid 12) := box12138_5_gram6_run0Rows.map Grid.ofRows
private theorem box12138_5_gram6_run0_eq : (box12138_5_gram5_left.bind (run row12138Orientation.signs 8 0x91848174849187ba84b981b9b4a8b198)) = box12138_5_gram6_run0 := by decide +kernel

private theorem box12138_5_gram6_run : box12138_5_gram5_left.bind (run row12138Orientation.signs 8 0x91848174849187ba84b981b9b4a8b198) = box12138_5_gram6_run0 :=
  box12138_5_gram6_run0_eq

def box12138_5_gram6 : Tree 12 := .close 8 0x91848174849187ba84b981b9b4a8b198
private theorem box12138_5_gram6_checked : box12138_5_gram6.checkToFrom row12138Orientation.signs (fun _ => false) box12138_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box12138_5_gram6_run (by decide +kernel)

private def box12138_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_5_gram5_right.bind (run row12138Orientation.signs 2 0x87ba95b8))).map Grid.toRows)
private def box12138_5_gram7_run0 : Option (Grid 12) := box12138_5_gram7_run0Rows.map Grid.ofRows
private theorem box12138_5_gram7_run0_eq : (box12138_5_gram5_right.bind (run row12138Orientation.signs 2 0x87ba95b8)) = box12138_5_gram7_run0 := by decide +kernel

private theorem box12138_5_gram7_run : box12138_5_gram5_right.bind (run row12138Orientation.signs 2 0x87ba95b8) = box12138_5_gram7_run0 :=
  box12138_5_gram7_run0_eq

private def box12138_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_5_gram7_run0 0 0 8 10 (-91085501829273) false).map Grid.toRows)
private def box12138_5_gram7_left : Option (Grid 12) := box12138_5_gram7_leftRows.map Grid.ofRows
private theorem box12138_5_gram7_left_eq : splitChild? row12138Orientation.signs box12138_5_gram7_run0 0 0 8 10 (-91085501829273) false = box12138_5_gram7_left := by decide +kernel

private def box12138_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_5_gram7_run0 0 0 8 10 (-91085501829273) true).map Grid.toRows)
private def box12138_5_gram7_right : Option (Grid 12) := box12138_5_gram7_rightRows.map Grid.ofRows
private theorem box12138_5_gram7_right_eq : splitChild? row12138Orientation.signs box12138_5_gram7_run0 0 0 8 10 (-91085501829273) true = box12138_5_gram7_right := by decide +kernel

private def box12138_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_5_gram7_left.bind (run row12138Orientation.signs 32 0x419884a68196918686a581946184816465929562869196718471927172618641612096ba64bab4a961a965a86497a9b687a684a68194608496718640612064a861a7a19784a66084864087ba86baa9b886a784a6))).map Grid.toRows)
private def box12138_5_gram8_run0 : Option (Grid 12) := box12138_5_gram8_run0Rows.map Grid.ofRows
private theorem box12138_5_gram8_run0_eq : (box12138_5_gram7_left.bind (run row12138Orientation.signs 32 0x419884a68196918686a581946184816465929562869196718471927172618641612096ba64bab4a961a965a86497a9b687a684a68194608496718640612064a861a7a19784a66084864087ba86baa9b886a784a6)) = box12138_5_gram8_run0 := by decide +kernel

private def box12138_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_5_gram8_run0.bind (run row12138Orientation.signs 10 0x419884a68196918686a581946184816465929562))).map Grid.toRows)
private def box12138_5_gram8_run32 : Option (Grid 12) := box12138_5_gram8_run32Rows.map Grid.ofRows
private theorem box12138_5_gram8_run32_eq : (box12138_5_gram8_run0.bind (run row12138Orientation.signs 10 0x419884a68196918686a581946184816465929562)) = box12138_5_gram8_run32 := by decide +kernel

private theorem box12138_5_gram8_run : box12138_5_gram7_left.bind (run row12138Orientation.signs 42 0x419884a68196918686a581946184816465929562869196718471927172618641612096ba64bab4a961a965a86497a9b687a684a68194608496718640612064a861a7a19784a66084864087ba86baa9b886a784a6) = box12138_5_gram8_run32 :=
  run_from_eq row12138Orientation.signs 32 10 0x419884a68196918686a581946184816465929562869196718471927172618641612096ba64bab4a961a965a86497a9b687a684a68194608496718640612064a861a7a19784a66084864087ba86baa9b886a784a6 box12138_5_gram8_run0_eq (box12138_5_gram8_run32_eq)

def box12138_5_gram8 : Tree 12 := .close 42 0x419884a68196918686a581946184816465929562869196718471927172618641612096ba64bab4a961a965a86497a9b687a684a68194608496718640612064a861a7a19784a66084864087ba86baa9b886a784a6
private theorem box12138_5_gram8_checked : box12138_5_gram8.checkToFrom row12138Orientation.signs (fun _ => false) box12138_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box12138_5_gram8_run (by decide +kernel)

private def box12138_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_5_gram7_right.bind (run row12138Orientation.signs 32 0x864084ba64ba84b9b4a964a9a9b660849671403196ba43bab4a961a9a3b861a76497a197a3769671a980612063a8a38784a6a0866084846087ba86ba86a7a085))).map Grid.toRows)
private def box12138_5_gram9_run0 : Option (Grid 12) := box12138_5_gram9_run0Rows.map Grid.ofRows
private theorem box12138_5_gram9_run0_eq : (box12138_5_gram7_right.bind (run row12138Orientation.signs 32 0x864084ba64ba84b9b4a964a9a9b660849671403196ba43bab4a961a9a3b861a76497a197a3769671a980612063a8a38784a6a0866084846087ba86ba86a7a085)) = box12138_5_gram9_run0 := by decide +kernel

private theorem box12138_5_gram9_run : box12138_5_gram7_right.bind (run row12138Orientation.signs 32 0x864084ba64ba84b9b4a964a9a9b660849671403196ba43bab4a961a9a3b861a76497a197a3769671a980612063a8a38784a6a0866084846087ba86ba86a7a085) = box12138_5_gram9_run0 :=
  box12138_5_gram9_run0_eq

def box12138_5_gram9 : Tree 12 := .close 32 0x864084ba64ba84b9b4a964a9a9b660849671403196ba43bab4a961a9a3b861a76497a197a3769671a980612063a8a38784a6a0866084846087ba86ba86a7a085
private theorem box12138_5_gram9_checked : box12138_5_gram9.checkToFrom row12138Orientation.signs (fun _ => false) box12138_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box12138_5_gram9_run (by decide +kernel)

def box12138_5_gram7 : Tree 12 := .split 2 0x87ba95b8 8 10 (-91085501829273) box12138_5_gram8 box12138_5_gram9
private theorem box12138_5_gram7_checked : box12138_5_gram7.checkToFrom row12138Orientation.signs (fun _ => false) box12138_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box12138_5_gram7_run box12138_5_gram7_left_eq box12138_5_gram7_right_eq box12138_5_gram8_checked box12138_5_gram9_checked

def box12138_5_gram5 : Tree 12 := .split 3 0x819484a686ba 8 11 (-67626654292128) box12138_5_gram6 box12138_5_gram7
private theorem box12138_5_gram5_checked : box12138_5_gram5.checkToFrom row12138Orientation.signs (fun _ => false) box12138_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box12138_5_gram5_run box12138_5_gram5_left_eq box12138_5_gram5_right_eq box12138_5_gram6_checked box12138_5_gram7_checked

private def box12138_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_5_gram4_right.bind (run row12138Orientation.signs 2 0x86a5a085))).map Grid.toRows)
private def box12138_5_gram10_run0 : Option (Grid 12) := box12138_5_gram10_run0Rows.map Grid.ofRows
private theorem box12138_5_gram10_run0_eq : (box12138_5_gram4_right.bind (run row12138Orientation.signs 2 0x86a5a085)) = box12138_5_gram10_run0 := by decide +kernel

private theorem box12138_5_gram10_run : box12138_5_gram4_right.bind (run row12138Orientation.signs 2 0x86a5a085) = box12138_5_gram10_run0 :=
  box12138_5_gram10_run0_eq

private def box12138_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_5_gram10_run0 0 0 8 11 (-67626654292128) false).map Grid.toRows)
private def box12138_5_gram10_left : Option (Grid 12) := box12138_5_gram10_leftRows.map Grid.ofRows
private theorem box12138_5_gram10_left_eq : splitChild? row12138Orientation.signs box12138_5_gram10_run0 0 0 8 11 (-67626654292128) false = box12138_5_gram10_left := by decide +kernel

private def box12138_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_5_gram10_run0 0 0 8 11 (-67626654292128) true).map Grid.toRows)
private def box12138_5_gram10_right : Option (Grid 12) := box12138_5_gram10_rightRows.map Grid.ofRows
private theorem box12138_5_gram10_right_eq : splitChild? row12138Orientation.signs box12138_5_gram10_run0 0 0 8 11 (-67626654292128) true = box12138_5_gram10_right := by decide +kernel

private def box12138_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_5_gram10_left.bind (run row12138Orientation.signs 11 0xb062603232b1b231b031b198819484b981b9b4a8b083))).map Grid.toRows)
private def box12138_5_gram11_run0 : Option (Grid 12) := box12138_5_gram11_run0Rows.map Grid.ofRows
private theorem box12138_5_gram11_run0_eq : (box12138_5_gram10_left.bind (run row12138Orientation.signs 11 0xb062603232b1b231b031b198819484b981b9b4a8b083)) = box12138_5_gram11_run0 := by decide +kernel

private theorem box12138_5_gram11_run : box12138_5_gram10_left.bind (run row12138Orientation.signs 11 0xb062603232b1b231b031b198819484b981b9b4a8b083) = box12138_5_gram11_run0 :=
  box12138_5_gram11_run0_eq

def box12138_5_gram11 : Tree 12 := .close 11 0xb062603232b1b231b031b198819484b981b9b4a8b083
private theorem box12138_5_gram11_checked : box12138_5_gram11.checkToFrom row12138Orientation.signs (fun _ => false) box12138_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box12138_5_gram11_run (by decide +kernel)

private def box12138_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_5_gram10_right.bind (run row12138Orientation.signs 25 0x431043bab4a9a3b8a9b64086a3769671a98061306420612063a860a884a642a6a086a285826586ba65a886a7a38587ba53b8))).map Grid.toRows)
private def box12138_5_gram12_run0 : Option (Grid 12) := box12138_5_gram12_run0Rows.map Grid.ofRows
private theorem box12138_5_gram12_run0_eq : (box12138_5_gram10_right.bind (run row12138Orientation.signs 25 0x431043bab4a9a3b8a9b64086a3769671a98061306420612063a860a884a642a6a086a285826586ba65a886a7a38587ba53b8)) = box12138_5_gram12_run0 := by decide +kernel

private theorem box12138_5_gram12_run : box12138_5_gram10_right.bind (run row12138Orientation.signs 25 0x431043bab4a9a3b8a9b64086a3769671a98061306420612063a860a884a642a6a086a285826586ba65a886a7a38587ba53b8) = box12138_5_gram12_run0 :=
  box12138_5_gram12_run0_eq

def box12138_5_gram12 : Tree 12 := .close 25 0x431043bab4a9a3b8a9b64086a3769671a98061306420612063a860a884a642a6a086a285826586ba65a886a7a38587ba53b8
private theorem box12138_5_gram12_checked : box12138_5_gram12.checkToFrom row12138Orientation.signs (fun _ => false) box12138_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box12138_5_gram12_run (by decide +kernel)

def box12138_5_gram10 : Tree 12 := .split 2 0x86a5a085 8 11 (-67626654292128) box12138_5_gram11 box12138_5_gram12
private theorem box12138_5_gram10_checked : box12138_5_gram10.checkToFrom row12138Orientation.signs (fun _ => false) box12138_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box12138_5_gram10_run box12138_5_gram10_left_eq box12138_5_gram10_right_eq box12138_5_gram11_checked box12138_5_gram12_checked

def box12138_5_gram4 : Tree 12 := .split 0 0x0 8 10 (-68496136840153) box12138_5_gram5 box12138_5_gram10
private theorem box12138_5_gram4_checked : box12138_5_gram4.checkToFrom row12138Orientation.signs (fun _ => false) box12138_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box12138_5_gram4_run box12138_5_gram4_left_eq box12138_5_gram4_right_eq box12138_5_gram5_checked box12138_5_gram10_checked

def box12138_5_gram2 : Tree 12 := .split 26 0x2130321042972197a074927140318490958021304310321064979671904140312130612043103210219792714031213043103210 8 11 (-111935901722341) box12138_5_gram3 box12138_5_gram4
private theorem box12138_5_gram2_checked : box12138_5_gram2.checkToFrom row12138Orientation.signs (fun _ => false) box12138_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box12138_5_gram2_run box12138_5_gram2_left_eq box12138_5_gram2_right_eq box12138_5_gram3_checked box12138_5_gram4_checked

def box12138_5_gram0 : Tree 12 := .split 40 0x90414031213043103210219772b6b27692714031213043103210219772b6b2769271403121303210219772b6b276439192712130321096a764a761a7649772b6b2a686b592b5b194a974a1749174b173 8 10 (-113674866818392) box12138_5_gram1 box12138_5_gram2
private theorem box12138_5_gram0_checked : box12138_5_gram0.checkToFrom row12138Orientation.signs (fun _ => false) box12138_5_start = true :=
  Tree.checkToFrom_split_eq box12138_5_gram0_run box12138_5_gram0_left_eq box12138_5_gram0_right_eq box12138_5_gram1_checked box12138_5_gram2_checked

def box12138_5 : CoherenceTree 12 := .box box12138_5_gram0

theorem box12138_5_checked : box12138_5.withAngles row12138Pattern row12138Orientation.signs row12138Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12138Pattern) (s := row12138Orientation.signs) (cuts := row12138Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12138_5_gram0)
    box12138_5_start_eq box12138_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
