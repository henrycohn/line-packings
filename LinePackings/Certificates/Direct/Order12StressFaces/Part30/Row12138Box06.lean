module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12138 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12138_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12138Pattern row12138Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box12138_6_start : Option (Grid 12) := box12138_6_startRows.map Grid.ofRows
private theorem box12138_6_start_eq : (some (angleStart row12138Pattern row12138Cuts (207482242207841, 207851678114774))) = box12138_6_start := by decide +kernel

private def box12138_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_6_start.bind (run row12138Orientation.signs 32 0x219772b6b276927140312130431032106497219772b6b2769671927140316120431072b6b27640312130321072b6b27643912130321096a764a761a772b686b592b5b194a9749174b173))).map Grid.toRows)
private def box12138_6_gram0_run0 : Option (Grid 12) := box12138_6_gram0_run0Rows.map Grid.ofRows
private theorem box12138_6_gram0_run0_eq : (box12138_6_start.bind (run row12138Orientation.signs 32 0x219772b6b276927140312130431032106497219772b6b2769671927140316120431072b6b27640312130321072b6b27643912130321096a764a761a772b686b592b5b194a9749174b173)) = box12138_6_gram0_run0 := by decide +kernel

private def box12138_6_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_6_gram0_run0.bind (run row12138Orientation.signs 5 0x219772b6b27692714031))).map Grid.toRows)
private def box12138_6_gram0_run32 : Option (Grid 12) := box12138_6_gram0_run32Rows.map Grid.ofRows
private theorem box12138_6_gram0_run32_eq : (box12138_6_gram0_run0.bind (run row12138Orientation.signs 5 0x219772b6b27692714031)) = box12138_6_gram0_run32 := by decide +kernel

private theorem box12138_6_gram0_run : box12138_6_start.bind (run row12138Orientation.signs 37 0x219772b6b276927140312130431032106497219772b6b2769671927140316120431072b6b27640312130321072b6b27643912130321096a764a761a772b686b592b5b194a9749174b173) = box12138_6_gram0_run32 :=
  run_from_eq row12138Orientation.signs 32 5 0x219772b6b276927140312130431032106497219772b6b2769671927140316120431072b6b27640312130321072b6b27643912130321096a764a761a772b686b592b5b194a9749174b173 box12138_6_gram0_run0_eq (box12138_6_gram0_run32_eq)

private def box12138_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_6_gram0_run32 0 0 8 10 (-114558913835408) false).map Grid.toRows)
private def box12138_6_gram0_left : Option (Grid 12) := box12138_6_gram0_leftRows.map Grid.ofRows
private theorem box12138_6_gram0_left_eq : splitChild? row12138Orientation.signs box12138_6_gram0_run32 0 0 8 10 (-114558913835408) false = box12138_6_gram0_left := by decide +kernel

private def box12138_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_6_gram0_run32 0 0 8 10 (-114558913835408) true).map Grid.toRows)
private def box12138_6_gram0_right : Option (Grid 12) := box12138_6_gram0_rightRows.map Grid.ofRows
private theorem box12138_6_gram0_right_eq : splitChild? row12138Orientation.signs box12138_6_gram0_run32 0 0 8 10 (-114558913835408) true = box12138_6_gram0_right := by decide +kernel

private def box12138_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_6_gram0_left.bind (run row12138Orientation.signs 32 0x40868674807370814081847187418641612074ba61a9b4a864a86198a9b687b684a6819460848674a86484919671874184908640612064bab4a861a7a1972197a9b684a686a481946084967192719041403184908640213061204310321086ba64bab4a861a7a197219784a6a98586a4927190414031213043103210))).map Grid.toRows)
private def box12138_6_gram1_run0 : Option (Grid 12) := box12138_6_gram1_run0Rows.map Grid.ofRows
private theorem box12138_6_gram1_run0_eq : (box12138_6_gram0_left.bind (run row12138Orientation.signs 32 0x40868674807370814081847187418641612074ba61a9b4a864a86198a9b687b684a6819460848674a86484919671874184908640612064bab4a861a7a1972197a9b684a686a481946084967192719041403184908640213061204310321086ba64bab4a861a7a197219784a6a98586a4927190414031213043103210)) = box12138_6_gram1_run0 := by decide +kernel

private def box12138_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_6_gram1_run0.bind (run row12138Orientation.signs 30 0x40868674807370814081847187418641612074ba61a9b4a864a86198a9b687b684a6819460848674a86484919671874184908640612064bab4a861a7))).map Grid.toRows)
private def box12138_6_gram1_run32 : Option (Grid 12) := box12138_6_gram1_run32Rows.map Grid.ofRows
private theorem box12138_6_gram1_run32_eq : (box12138_6_gram1_run0.bind (run row12138Orientation.signs 30 0x40868674807370814081847187418641612074ba61a9b4a864a86198a9b687b684a6819460848674a86484919671874184908640612064bab4a861a7)) = box12138_6_gram1_run32 := by decide +kernel

private theorem box12138_6_gram1_run : box12138_6_gram0_left.bind (run row12138Orientation.signs 62 0x40868674807370814081847187418641612074ba61a9b4a864a86198a9b687b684a6819460848674a86484919671874184908640612064bab4a861a7a1972197a9b684a686a481946084967192719041403184908640213061204310321086ba64bab4a861a7a197219784a6a98586a4927190414031213043103210) = box12138_6_gram1_run32 :=
  run_from_eq row12138Orientation.signs 32 30 0x40868674807370814081847187418641612074ba61a9b4a864a86198a9b687b684a6819460848674a86484919671874184908640612064bab4a861a7a1972197a9b684a686a481946084967192719041403184908640213061204310321086ba64bab4a861a7a197219784a6a98586a4927190414031213043103210 box12138_6_gram1_run0_eq (box12138_6_gram1_run32_eq)

def box12138_6_gram1 : Tree 12 := .close 62 0x40868674807370814081847187418641612074ba61a9b4a864a86198a9b687b684a6819460848674a86484919671874184908640612064bab4a861a7a1972197a9b684a686a481946084967192719041403184908640213061204310321086ba64bab4a861a7a197219784a6a98586a4927190414031213043103210
private theorem box12138_6_gram1_checked : box12138_6_gram1.checkToFrom row12138Orientation.signs (fun _ => false) box12138_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box12138_6_gram1_run (by decide +kernel)

private def box12138_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_6_gram0_right.bind (run row12138Orientation.signs 32 0x2130321064972197967192718490958021306120321050982197a07492719041403121304310321095b8219792714031213043103210219792714031213043103210219792714031213043103210219792714031213043103210))).map Grid.toRows)
private def box12138_6_gram2_run0 : Option (Grid 12) := box12138_6_gram2_run0Rows.map Grid.ofRows
private theorem box12138_6_gram2_run0_eq : (box12138_6_gram0_right.bind (run row12138Orientation.signs 32 0x2130321064972197967192718490958021306120321050982197a07492719041403121304310321095b8219792714031213043103210219792714031213043103210219792714031213043103210219792714031213043103210)) = box12138_6_gram2_run0 := by decide +kernel

private def box12138_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_6_gram2_run0.bind (run row12138Orientation.signs 13 0x2130321064972197967192718490958021306120321050982197))).map Grid.toRows)
private def box12138_6_gram2_run32 : Option (Grid 12) := box12138_6_gram2_run32Rows.map Grid.ofRows
private theorem box12138_6_gram2_run32_eq : (box12138_6_gram2_run0.bind (run row12138Orientation.signs 13 0x2130321064972197967192718490958021306120321050982197)) = box12138_6_gram2_run32 := by decide +kernel

private theorem box12138_6_gram2_run : box12138_6_gram0_right.bind (run row12138Orientation.signs 45 0x2130321064972197967192718490958021306120321050982197a07492719041403121304310321095b8219792714031213043103210219792714031213043103210219792714031213043103210219792714031213043103210) = box12138_6_gram2_run32 :=
  run_from_eq row12138Orientation.signs 32 13 0x2130321064972197967192718490958021306120321050982197a07492719041403121304310321095b8219792714031213043103210219792714031213043103210219792714031213043103210219792714031213043103210 box12138_6_gram2_run0_eq (box12138_6_gram2_run32_eq)

private def box12138_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_6_gram2_run32 0 0 8 11 (-114447857107288) false).map Grid.toRows)
private def box12138_6_gram2_left : Option (Grid 12) := box12138_6_gram2_leftRows.map Grid.ofRows
private theorem box12138_6_gram2_left_eq : splitChild? row12138Orientation.signs box12138_6_gram2_run32 0 0 8 11 (-114447857107288) false = box12138_6_gram2_left := by decide +kernel

private def box12138_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_6_gram2_run32 0 0 8 11 (-114447857107288) true).map Grid.toRows)
private def box12138_6_gram2_right : Option (Grid 12) := box12138_6_gram2_rightRows.map Grid.ofRows
private theorem box12138_6_gram2_right_eq : splitChild? row12138Orientation.signs box12138_6_gram2_run32 0 0 8 11 (-114447857107288) true = box12138_6_gram2_right := by decide +kernel

private def box12138_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_6_gram2_left.bind (run row12138Orientation.signs 1 0xb598))).map Grid.toRows)
private def box12138_6_gram3_run0 : Option (Grid 12) := box12138_6_gram3_run0Rows.map Grid.ofRows
private theorem box12138_6_gram3_run0_eq : (box12138_6_gram2_left.bind (run row12138Orientation.signs 1 0xb598)) = box12138_6_gram3_run0 := by decide +kernel

private theorem box12138_6_gram3_run : box12138_6_gram2_left.bind (run row12138Orientation.signs 1 0xb598) = box12138_6_gram3_run0 :=
  box12138_6_gram3_run0_eq

def box12138_6_gram3 : Tree 12 := .close 1 0xb598
private theorem box12138_6_gram3_checked : box12138_6_gram3.checkToFrom row12138Orientation.signs (fun _ => false) box12138_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box12138_6_gram3_run (by decide +kernel)

private theorem box12138_6_gram4_run : box12138_6_gram2_right.bind (run row12138Orientation.signs 0 0x0) = box12138_6_gram2_right :=
  run_from_zero row12138Orientation.signs 0 box12138_6_gram2_right

private def box12138_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_6_gram2_right 0 0 8 10 (-69482316349829) false).map Grid.toRows)
private def box12138_6_gram4_left : Option (Grid 12) := box12138_6_gram4_leftRows.map Grid.ofRows
private theorem box12138_6_gram4_left_eq : splitChild? row12138Orientation.signs box12138_6_gram2_right 0 0 8 10 (-69482316349829) false = box12138_6_gram4_left := by decide +kernel

private def box12138_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_6_gram2_right 0 0 8 10 (-69482316349829) true).map Grid.toRows)
private def box12138_6_gram4_right : Option (Grid 12) := box12138_6_gram4_rightRows.map Grid.ofRows
private theorem box12138_6_gram4_right_eq : splitChild? row12138Orientation.signs box12138_6_gram2_right 0 0 8 10 (-69482316349829) true = box12138_6_gram4_right := by decide +kernel

private def box12138_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_6_gram4_left.bind (run row12138Orientation.signs 3 0x819484a686ba))).map Grid.toRows)
private def box12138_6_gram5_run0 : Option (Grid 12) := box12138_6_gram5_run0Rows.map Grid.ofRows
private theorem box12138_6_gram5_run0_eq : (box12138_6_gram4_left.bind (run row12138Orientation.signs 3 0x819484a686ba)) = box12138_6_gram5_run0 := by decide +kernel

private theorem box12138_6_gram5_run : box12138_6_gram4_left.bind (run row12138Orientation.signs 3 0x819484a686ba) = box12138_6_gram5_run0 :=
  box12138_6_gram5_run0_eq

private def box12138_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_6_gram5_run0 0 0 8 11 (-69426787985769) false).map Grid.toRows)
private def box12138_6_gram5_left : Option (Grid 12) := box12138_6_gram5_leftRows.map Grid.ofRows
private theorem box12138_6_gram5_left_eq : splitChild? row12138Orientation.signs box12138_6_gram5_run0 0 0 8 11 (-69426787985769) false = box12138_6_gram5_left := by decide +kernel

private def box12138_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_6_gram5_run0 0 0 8 11 (-69426787985769) true).map Grid.toRows)
private def box12138_6_gram5_right : Option (Grid 12) := box12138_6_gram5_rightRows.map Grid.ofRows
private theorem box12138_6_gram5_right_eq : splitChild? row12138Orientation.signs box12138_6_gram5_run0 0 0 8 11 (-69426787985769) true = box12138_6_gram5_right := by decide +kernel

private def box12138_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_6_gram5_left.bind (run row12138Orientation.signs 8 0x91848174849187ba84b981b9b4a8b198))).map Grid.toRows)
private def box12138_6_gram6_run0 : Option (Grid 12) := box12138_6_gram6_run0Rows.map Grid.ofRows
private theorem box12138_6_gram6_run0_eq : (box12138_6_gram5_left.bind (run row12138Orientation.signs 8 0x91848174849187ba84b981b9b4a8b198)) = box12138_6_gram6_run0 := by decide +kernel

private theorem box12138_6_gram6_run : box12138_6_gram5_left.bind (run row12138Orientation.signs 8 0x91848174849187ba84b981b9b4a8b198) = box12138_6_gram6_run0 :=
  box12138_6_gram6_run0_eq

def box12138_6_gram6 : Tree 12 := .close 8 0x91848174849187ba84b981b9b4a8b198
private theorem box12138_6_gram6_checked : box12138_6_gram6.checkToFrom row12138Orientation.signs (fun _ => false) box12138_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box12138_6_gram6_run (by decide +kernel)

private def box12138_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_6_gram5_right.bind (run row12138Orientation.signs 2 0x87ba95b8))).map Grid.toRows)
private def box12138_6_gram7_run0 : Option (Grid 12) := box12138_6_gram7_run0Rows.map Grid.ofRows
private theorem box12138_6_gram7_run0_eq : (box12138_6_gram5_right.bind (run row12138Orientation.signs 2 0x87ba95b8)) = box12138_6_gram7_run0 := by decide +kernel

private theorem box12138_6_gram7_run : box12138_6_gram5_right.bind (run row12138Orientation.signs 2 0x87ba95b8) = box12138_6_gram7_run0 :=
  box12138_6_gram7_run0_eq

private def box12138_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_6_gram7_run0 0 0 8 10 (-92020615092619) false).map Grid.toRows)
private def box12138_6_gram7_left : Option (Grid 12) := box12138_6_gram7_leftRows.map Grid.ofRows
private theorem box12138_6_gram7_left_eq : splitChild? row12138Orientation.signs box12138_6_gram7_run0 0 0 8 10 (-92020615092619) false = box12138_6_gram7_left := by decide +kernel

private def box12138_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_6_gram7_run0 0 0 8 10 (-92020615092619) true).map Grid.toRows)
private def box12138_6_gram7_right : Option (Grid 12) := box12138_6_gram7_rightRows.map Grid.ofRows
private theorem box12138_6_gram7_right_eq : splitChild? row12138Orientation.signs box12138_6_gram7_run0 0 0 8 10 (-92020615092619) true = box12138_6_gram7_right := by decide +kernel

private def box12138_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_6_gram7_left.bind (run row12138Orientation.signs 32 0x9562927172612160613096ba63b865a861b760b763a770b6b076b184b08470846084a391408184718640b4a96497a197a9b687a684a6b076819470848173408196718640612061b861a76497a197a9b687a684a6819460849671864086ba64a886a761a7a19784a6864087ba86baa9b886a784a6))).map Grid.toRows)
private def box12138_6_gram8_run0 : Option (Grid 12) := box12138_6_gram8_run0Rows.map Grid.ofRows
private theorem box12138_6_gram8_run0_eq : (box12138_6_gram7_left.bind (run row12138Orientation.signs 32 0x9562927172612160613096ba63b865a861b760b763a770b6b076b184b08470846084a391408184718640b4a96497a197a9b687a684a6b076819470848173408196718640612061b861a76497a197a9b687a684a6819460849671864086ba64a886a761a7a19784a6864087ba86baa9b886a784a6)) = box12138_6_gram8_run0 := by decide +kernel

private def box12138_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_6_gram8_run0.bind (run row12138Orientation.signs 26 0x9562927172612160613096ba63b865a861b760b763a770b6b076b184b08470846084a391408184718640b4a96497a197a9b687a6))).map Grid.toRows)
private def box12138_6_gram8_run32 : Option (Grid 12) := box12138_6_gram8_run32Rows.map Grid.ofRows
private theorem box12138_6_gram8_run32_eq : (box12138_6_gram8_run0.bind (run row12138Orientation.signs 26 0x9562927172612160613096ba63b865a861b760b763a770b6b076b184b08470846084a391408184718640b4a96497a197a9b687a6)) = box12138_6_gram8_run32 := by decide +kernel

private theorem box12138_6_gram8_run : box12138_6_gram7_left.bind (run row12138Orientation.signs 58 0x9562927172612160613096ba63b865a861b760b763a770b6b076b184b08470846084a391408184718640b4a96497a197a9b687a684a6b076819470848173408196718640612061b861a76497a197a9b687a684a6819460849671864086ba64a886a761a7a19784a6864087ba86baa9b886a784a6) = box12138_6_gram8_run32 :=
  run_from_eq row12138Orientation.signs 32 26 0x9562927172612160613096ba63b865a861b760b763a770b6b076b184b08470846084a391408184718640b4a96497a197a9b687a684a6b076819470848173408196718640612061b861a76497a197a9b687a684a6819460849671864086ba64a886a761a7a19784a6864087ba86baa9b886a784a6 box12138_6_gram8_run0_eq (box12138_6_gram8_run32_eq)

def box12138_6_gram8 : Tree 12 := .close 58 0x9562927172612160613096ba63b865a861b760b763a770b6b076b184b08470846084a391408184718640b4a96497a197a9b687a684a6b076819470848173408196718640612061b861a76497a197a9b687a684a6819460849671864086ba64a886a761a7a19784a6864087ba86baa9b886a784a6
private theorem box12138_6_gram8_checked : box12138_6_gram8.checkToFrom row12138Orientation.signs (fun _ => false) box12138_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box12138_6_gram8_run (by decide +kernel)

private def box12138_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_6_gram7_right.bind (run row12138Orientation.signs 32 0xa96496716471612074ba64bab4a961972197a9b66084927172618460612096ba64976197a9b684a660849671846096ba61a961a76497a1979671a980612084a6a086608486ba86a7a085))).map Grid.toRows)
private def box12138_6_gram9_run0 : Option (Grid 12) := box12138_6_gram9_run0Rows.map Grid.ofRows
private theorem box12138_6_gram9_run0_eq : (box12138_6_gram7_right.bind (run row12138Orientation.signs 32 0xa96496716471612074ba64bab4a961972197a9b66084927172618460612096ba64976197a9b684a660849671846096ba61a961a76497a1979671a980612084a6a086608486ba86a7a085)) = box12138_6_gram9_run0 := by decide +kernel

private def box12138_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_6_gram9_run0.bind (run row12138Orientation.signs 5 0xa96496716471612074ba))).map Grid.toRows)
private def box12138_6_gram9_run32 : Option (Grid 12) := box12138_6_gram9_run32Rows.map Grid.ofRows
private theorem box12138_6_gram9_run32_eq : (box12138_6_gram9_run0.bind (run row12138Orientation.signs 5 0xa96496716471612074ba)) = box12138_6_gram9_run32 := by decide +kernel

private theorem box12138_6_gram9_run : box12138_6_gram7_right.bind (run row12138Orientation.signs 37 0xa96496716471612074ba64bab4a961972197a9b66084927172618460612096ba64976197a9b684a660849671846096ba61a961a76497a1979671a980612084a6a086608486ba86a7a085) = box12138_6_gram9_run32 :=
  run_from_eq row12138Orientation.signs 32 5 0xa96496716471612074ba64bab4a961972197a9b66084927172618460612096ba64976197a9b684a660849671846096ba61a961a76497a1979671a980612084a6a086608486ba86a7a085 box12138_6_gram9_run0_eq (box12138_6_gram9_run32_eq)

def box12138_6_gram9 : Tree 12 := .close 37 0xa96496716471612074ba64bab4a961972197a9b66084927172618460612096ba64976197a9b684a660849671846096ba61a961a76497a1979671a980612084a6a086608486ba86a7a085
private theorem box12138_6_gram9_checked : box12138_6_gram9.checkToFrom row12138Orientation.signs (fun _ => false) box12138_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box12138_6_gram9_run (by decide +kernel)

def box12138_6_gram7 : Tree 12 := .split 2 0x87ba95b8 8 10 (-92020615092619) box12138_6_gram8 box12138_6_gram9
private theorem box12138_6_gram7_checked : box12138_6_gram7.checkToFrom row12138Orientation.signs (fun _ => false) box12138_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box12138_6_gram7_run box12138_6_gram7_left_eq box12138_6_gram7_right_eq box12138_6_gram8_checked box12138_6_gram9_checked

def box12138_6_gram5 : Tree 12 := .split 3 0x819484a686ba 8 11 (-69426787985769) box12138_6_gram6 box12138_6_gram7
private theorem box12138_6_gram5_checked : box12138_6_gram5.checkToFrom row12138Orientation.signs (fun _ => false) box12138_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box12138_6_gram5_run box12138_6_gram5_left_eq box12138_6_gram5_right_eq box12138_6_gram6_checked box12138_6_gram7_checked

private def box12138_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_6_gram4_right.bind (run row12138Orientation.signs 3 0x86a786a5a085))).map Grid.toRows)
private def box12138_6_gram10_run0 : Option (Grid 12) := box12138_6_gram10_run0Rows.map Grid.ofRows
private theorem box12138_6_gram10_run0_eq : (box12138_6_gram4_right.bind (run row12138Orientation.signs 3 0x86a786a5a085)) = box12138_6_gram10_run0 := by decide +kernel

private theorem box12138_6_gram10_run : box12138_6_gram4_right.bind (run row12138Orientation.signs 3 0x86a786a5a085) = box12138_6_gram10_run0 :=
  box12138_6_gram10_run0_eq

private def box12138_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_6_gram10_run0 0 0 8 11 (-69426787985769) false).map Grid.toRows)
private def box12138_6_gram10_left : Option (Grid 12) := box12138_6_gram10_leftRows.map Grid.ofRows
private theorem box12138_6_gram10_left_eq : splitChild? row12138Orientation.signs box12138_6_gram10_run0 0 0 8 11 (-69426787985769) false = box12138_6_gram10_left := by decide +kernel

private def box12138_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_6_gram10_run0 0 0 8 11 (-69426787985769) true).map Grid.toRows)
private def box12138_6_gram10_right : Option (Grid 12) := box12138_6_gram10_rightRows.map Grid.ofRows
private theorem box12138_6_gram10_right_eq : splitChild? row12138Orientation.signs box12138_6_gram10_run0 0 0 8 11 (-69426787985769) true = box12138_6_gram10_right := by decide +kernel

private def box12138_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_6_gram10_left.bind (run row12138Orientation.signs 19 0x817481b374837183438184718741843184b981b9b4a8b19887a68194849186b984b981b9b4a8))).map Grid.toRows)
private def box12138_6_gram11_run0 : Option (Grid 12) := box12138_6_gram11_run0Rows.map Grid.ofRows
private theorem box12138_6_gram11_run0_eq : (box12138_6_gram10_left.bind (run row12138Orientation.signs 19 0x817481b374837183438184718741843184b981b9b4a8b19887a68194849186b984b981b9b4a8)) = box12138_6_gram11_run0 := by decide +kernel

private theorem box12138_6_gram11_run : box12138_6_gram10_left.bind (run row12138Orientation.signs 19 0x817481b374837183438184718741843184b981b9b4a8b19887a68194849186b984b981b9b4a8) = box12138_6_gram11_run0 :=
  box12138_6_gram11_run0_eq

def box12138_6_gram11 : Tree 12 := .close 19 0x817481b374837183438184718741843184b981b9b4a8b19887a68194849186b984b981b9b4a8
private theorem box12138_6_gram11_checked : box12138_6_gram11.checkToFrom row12138Orientation.signs (fun _ => false) box12138_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box12138_6_gram11_run (by decide +kernel)

private def box12138_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_6_gram10_right.bind (run row12138Orientation.signs 25 0x43104086806464ba84b964b9b4a9a9b6967196ba61a9a9b6967161a7a197a9b69671a980612096b860a8a08686ba86a787ba))).map Grid.toRows)
private def box12138_6_gram12_run0 : Option (Grid 12) := box12138_6_gram12_run0Rows.map Grid.ofRows
private theorem box12138_6_gram12_run0_eq : (box12138_6_gram10_right.bind (run row12138Orientation.signs 25 0x43104086806464ba84b964b9b4a9a9b6967196ba61a9a9b6967161a7a197a9b69671a980612096b860a8a08686ba86a787ba)) = box12138_6_gram12_run0 := by decide +kernel

private theorem box12138_6_gram12_run : box12138_6_gram10_right.bind (run row12138Orientation.signs 25 0x43104086806464ba84b964b9b4a9a9b6967196ba61a9a9b6967161a7a197a9b69671a980612096b860a8a08686ba86a787ba) = box12138_6_gram12_run0 :=
  box12138_6_gram12_run0_eq

def box12138_6_gram12 : Tree 12 := .close 25 0x43104086806464ba84b964b9b4a9a9b6967196ba61a9a9b6967161a7a197a9b69671a980612096b860a8a08686ba86a787ba
private theorem box12138_6_gram12_checked : box12138_6_gram12.checkToFrom row12138Orientation.signs (fun _ => false) box12138_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box12138_6_gram12_run (by decide +kernel)

def box12138_6_gram10 : Tree 12 := .split 3 0x86a786a5a085 8 11 (-69426787985769) box12138_6_gram11 box12138_6_gram12
private theorem box12138_6_gram10_checked : box12138_6_gram10.checkToFrom row12138Orientation.signs (fun _ => false) box12138_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box12138_6_gram10_run box12138_6_gram10_left_eq box12138_6_gram10_right_eq box12138_6_gram11_checked box12138_6_gram12_checked

def box12138_6_gram4 : Tree 12 := .split 0 0x0 8 10 (-69482316349829) box12138_6_gram5 box12138_6_gram10
private theorem box12138_6_gram4_checked : box12138_6_gram4.checkToFrom row12138Orientation.signs (fun _ => false) box12138_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box12138_6_gram4_run box12138_6_gram4_left_eq box12138_6_gram4_right_eq box12138_6_gram5_checked box12138_6_gram10_checked

def box12138_6_gram2 : Tree 12 := .split 45 0x2130321064972197967192718490958021306120321050982197a07492719041403121304310321095b8219792714031213043103210219792714031213043103210219792714031213043103210219792714031213043103210 8 11 (-114447857107288) box12138_6_gram3 box12138_6_gram4
private theorem box12138_6_gram2_checked : box12138_6_gram2.checkToFrom row12138Orientation.signs (fun _ => false) box12138_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box12138_6_gram2_run box12138_6_gram2_left_eq box12138_6_gram2_right_eq box12138_6_gram3_checked box12138_6_gram4_checked

def box12138_6_gram0 : Tree 12 := .split 37 0x219772b6b276927140312130431032106497219772b6b2769671927140316120431072b6b27640312130321072b6b27643912130321096a764a761a772b686b592b5b194a9749174b173 8 10 (-114558913835408) box12138_6_gram1 box12138_6_gram2
private theorem box12138_6_gram0_checked : box12138_6_gram0.checkToFrom row12138Orientation.signs (fun _ => false) box12138_6_start = true :=
  Tree.checkToFrom_split_eq box12138_6_gram0_run box12138_6_gram0_left_eq box12138_6_gram0_right_eq box12138_6_gram1_checked box12138_6_gram2_checked

def box12138_6 : CoherenceTree 12 := .box box12138_6_gram0

theorem box12138_6_checked : box12138_6.withAngles row12138Pattern row12138Orientation.signs row12138Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12138Pattern) (s := row12138Orientation.signs) (cuts := row12138Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12138_6_gram0)
    box12138_6_start_eq box12138_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
