module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_9_gram559_run : box36647_9_gram558_left.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram558_left :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram558_left

private def box36647_9_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram558_left 0 0 5 6 (72774703502950) false).map Grid.toRows)
private def box36647_9_gram559_left : Option (Grid 11) := box36647_9_gram559_leftRows.map Grid.ofRows
private theorem box36647_9_gram559_left_eq : splitChild? row36647Orientation.signs box36647_9_gram558_left 0 0 5 6 (72774703502950) false = box36647_9_gram559_left := by decide +kernel

private def box36647_9_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram558_left 0 0 5 6 (72774703502950) true).map Grid.toRows)
private def box36647_9_gram559_right : Option (Grid 11) := box36647_9_gram559_rightRows.map Grid.ofRows
private theorem box36647_9_gram559_right_eq : splitChild? row36647Orientation.signs box36647_9_gram558_left 0 0 5 6 (72774703502950) true = box36647_9_gram559_right := by decide +kernel

private def box36647_9_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram559_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_9_gram560_run0 : Option (Grid 11) := box36647_9_gram560_run0Rows.map Grid.ofRows
private theorem box36647_9_gram560_run0_eq : (box36647_9_gram559_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_9_gram560_run0 := by decide +kernel

private theorem box36647_9_gram560_run : box36647_9_gram559_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_9_gram560_run0 :=
  box36647_9_gram560_run0_eq

private def box36647_9_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram560_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram560_left : Option (Grid 11) := box36647_9_gram560_leftRows.map Grid.ofRows
private theorem box36647_9_gram560_left_eq : splitChild? row36647Orientation.signs box36647_9_gram560_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram560_left := by decide +kernel

private def box36647_9_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram560_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram560_right : Option (Grid 11) := box36647_9_gram560_rightRows.map Grid.ofRows
private theorem box36647_9_gram560_right_eq : splitChild? row36647Orientation.signs box36647_9_gram560_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram560_right := by decide +kernel

private def box36647_9_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram560_left.bind (run row36647Orientation.signs 4 0x82a6a49695648654))).map Grid.toRows)
private def box36647_9_gram561_run0 : Option (Grid 11) := box36647_9_gram561_run0Rows.map Grid.ofRows
private theorem box36647_9_gram561_run0_eq : (box36647_9_gram560_left.bind (run row36647Orientation.signs 4 0x82a6a49695648654)) = box36647_9_gram561_run0 := by decide +kernel

private theorem box36647_9_gram561_run : box36647_9_gram560_left.bind (run row36647Orientation.signs 4 0x82a6a49695648654) = box36647_9_gram561_run0 :=
  box36647_9_gram561_run0_eq

private def box36647_9_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram561_run0 0 0 4 5 (110497207829156) false).map Grid.toRows)
private def box36647_9_gram561_left : Option (Grid 11) := box36647_9_gram561_leftRows.map Grid.ofRows
private theorem box36647_9_gram561_left_eq : splitChild? row36647Orientation.signs box36647_9_gram561_run0 0 0 4 5 (110497207829156) false = box36647_9_gram561_left := by decide +kernel

private def box36647_9_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram561_run0 0 0 4 5 (110497207829156) true).map Grid.toRows)
private def box36647_9_gram561_right : Option (Grid 11) := box36647_9_gram561_rightRows.map Grid.ofRows
private theorem box36647_9_gram561_right_eq : splitChild? row36647Orientation.signs box36647_9_gram561_run0 0 0 4 5 (110497207829156) true = box36647_9_gram561_right := by decide +kernel

private def box36647_9_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram561_left.bind (run row36647Orientation.signs 8 0x8254425190515021a96421545042425142a621a6a46561949154))).map Grid.toRows)
private def box36647_9_gram562_run0 : Option (Grid 11) := box36647_9_gram562_run0Rows.map Grid.ofRows
private theorem box36647_9_gram562_run0_eq : (box36647_9_gram561_left.bind (run row36647Orientation.signs 8 0x8254425190515021a96421545042425142a621a6a46561949154)) = box36647_9_gram562_run0 := by decide +kernel

private def box36647_9_gram562_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram562_run0.bind (run row36647Orientation.signs 5 0x8254425190515021a964))).map Grid.toRows)
private def box36647_9_gram562_run8 : Option (Grid 11) := box36647_9_gram562_run8Rows.map Grid.ofRows
private theorem box36647_9_gram562_run8_eq : (box36647_9_gram562_run0.bind (run row36647Orientation.signs 5 0x8254425190515021a964)) = box36647_9_gram562_run8 := by decide +kernel

private theorem box36647_9_gram562_run : box36647_9_gram561_left.bind (run row36647Orientation.signs 13 0x8254425190515021a96421545042425142a621a6a46561949154) = box36647_9_gram562_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x8254425190515021a96421545042425142a621a6a46561949154 box36647_9_gram562_run0_eq (box36647_9_gram562_run8_eq)

private def box36647_9_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram562_run8 0 0 5 6 (60200535394214) false).map Grid.toRows)
private def box36647_9_gram562_left : Option (Grid 11) := box36647_9_gram562_leftRows.map Grid.ofRows
private theorem box36647_9_gram562_left_eq : splitChild? row36647Orientation.signs box36647_9_gram562_run8 0 0 5 6 (60200535394214) false = box36647_9_gram562_left := by decide +kernel

private def box36647_9_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram562_run8 0 0 5 6 (60200535394214) true).map Grid.toRows)
private def box36647_9_gram562_right : Option (Grid 11) := box36647_9_gram562_rightRows.map Grid.ofRows
private theorem box36647_9_gram562_right_eq : splitChild? row36647Orientation.signs box36647_9_gram562_run8 0 0 5 6 (60200535394214) true = box36647_9_gram562_right := by decide +kernel

private def box36647_9_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram562_left.bind (run row36647Orientation.signs 8 0x40a8a0848073a0626052874270427492405182a992a6749598a45042a96140515021a465a26542652165956461546152))).map Grid.toRows)
private def box36647_9_gram563_run0 : Option (Grid 11) := box36647_9_gram563_run0Rows.map Grid.ofRows
private theorem box36647_9_gram563_run0_eq : (box36647_9_gram562_left.bind (run row36647Orientation.signs 8 0x40a8a0848073a0626052874270427492405182a992a6749598a45042a96140515021a465a26542652165956461546152)) = box36647_9_gram563_run0 := by decide +kernel

private def box36647_9_gram563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram563_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a0626052874270427492405182a992a6749598a45042a9614051))).map Grid.toRows)
private def box36647_9_gram563_run8 : Option (Grid 11) := box36647_9_gram563_run8Rows.map Grid.ofRows
private theorem box36647_9_gram563_run8_eq : (box36647_9_gram563_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a0626052874270427492405182a992a6749598a45042a9614051)) = box36647_9_gram563_run8 := by decide +kernel

private def box36647_9_gram563_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram563_run8.bind (run row36647Orientation.signs 8 0x40a8a0848073a0626052874270427492))).map Grid.toRows)
private def box36647_9_gram563_run16 : Option (Grid 11) := box36647_9_gram563_run16Rows.map Grid.ofRows
private theorem box36647_9_gram563_run16_eq : (box36647_9_gram563_run8.bind (run row36647Orientation.signs 8 0x40a8a0848073a0626052874270427492)) = box36647_9_gram563_run16 := by decide +kernel

private theorem box36647_9_gram563_run : box36647_9_gram562_left.bind (run row36647Orientation.signs 24 0x40a8a0848073a0626052874270427492405182a992a6749598a45042a96140515021a465a26542652165956461546152) = box36647_9_gram563_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x40a8a0848073a0626052874270427492405182a992a6749598a45042a96140515021a465a26542652165956461546152 box36647_9_gram563_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x40a8a0848073a0626052874270427492405182a992a6749598a45042a9614051 box36647_9_gram563_run8_eq (box36647_9_gram563_run16_eq))

def box36647_9_gram563 : Tree 11 := .close 24 0x40a8a0848073a0626052874270427492405182a992a6749598a45042a96140515021a465a26542652165956461546152
private theorem box36647_9_gram563_checked : box36647_9_gram563.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram562_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram563_run (by decide +kernel)

private def box36647_9_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram562_right.bind (run row36647Orientation.signs 8 0x92a6a0525042a96140515021a2654265a165216561546152))).map Grid.toRows)
private def box36647_9_gram564_run0 : Option (Grid 11) := box36647_9_gram564_run0Rows.map Grid.ofRows
private theorem box36647_9_gram564_run0_eq : (box36647_9_gram562_right.bind (run row36647Orientation.signs 8 0x92a6a0525042a96140515021a2654265a165216561546152)) = box36647_9_gram564_run0 := by decide +kernel

private def box36647_9_gram564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram564_run0.bind (run row36647Orientation.signs 4 0x92a6a0525042a961))).map Grid.toRows)
private def box36647_9_gram564_run8 : Option (Grid 11) := box36647_9_gram564_run8Rows.map Grid.ofRows
private theorem box36647_9_gram564_run8_eq : (box36647_9_gram564_run0.bind (run row36647Orientation.signs 4 0x92a6a0525042a961)) = box36647_9_gram564_run8 := by decide +kernel

private theorem box36647_9_gram564_run : box36647_9_gram562_right.bind (run row36647Orientation.signs 12 0x92a6a0525042a96140515021a2654265a165216561546152) = box36647_9_gram564_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x92a6a0525042a96140515021a2654265a165216561546152 box36647_9_gram564_run0_eq (box36647_9_gram564_run8_eq)

private def box36647_9_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram564_run8 0 0 4 6 (-186220042930043) false).map Grid.toRows)
private def box36647_9_gram564_left : Option (Grid 11) := box36647_9_gram564_leftRows.map Grid.ofRows
private theorem box36647_9_gram564_left_eq : splitChild? row36647Orientation.signs box36647_9_gram564_run8 0 0 4 6 (-186220042930043) false = box36647_9_gram564_left := by decide +kernel

private def box36647_9_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram564_run8 0 0 4 6 (-186220042930043) true).map Grid.toRows)
private def box36647_9_gram564_right : Option (Grid 11) := box36647_9_gram564_rightRows.map Grid.ofRows
private theorem box36647_9_gram564_right_eq : splitChild? row36647Orientation.signs box36647_9_gram564_run8 0 0 4 6 (-186220042930043) true = box36647_9_gram564_right := by decide +kernel

private def box36647_9_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram564_left.bind (run row36647Orientation.signs 8 0xa075a765a08470838073a0628742804260a1821082a980a992a672a57065a0849864807374928742a042704290a1a7917691a9614051804182a981a992a686a4986476549154715474926052a0425042a961405150217495a465a1652165869495646154))).map Grid.toRows)
private def box36647_9_gram565_run0 : Option (Grid 11) := box36647_9_gram565_run0Rows.map Grid.ofRows
private theorem box36647_9_gram565_run0_eq : (box36647_9_gram564_left.bind (run row36647Orientation.signs 8 0xa075a765a08470838073a0628742804260a1821082a980a992a672a57065a0849864807374928742a042704290a1a7917691a9614051804182a981a992a686a4986476549154715474926052a0425042a961405150217495a465a1652165869495646154)) = box36647_9_gram565_run0 := by decide +kernel

private def box36647_9_gram565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram565_run0.bind (run row36647Orientation.signs 8 0xa075a765a08470838073a0628742804260a1821082a980a992a672a57065a0849864807374928742a042704290a1a7917691a9614051804182a981a992a686a4986476549154715474926052a0425042a9614051))).map Grid.toRows)
private def box36647_9_gram565_run8 : Option (Grid 11) := box36647_9_gram565_run8Rows.map Grid.ofRows
private theorem box36647_9_gram565_run8_eq : (box36647_9_gram565_run0.bind (run row36647Orientation.signs 8 0xa075a765a08470838073a0628742804260a1821082a980a992a672a57065a0849864807374928742a042704290a1a7917691a9614051804182a981a992a686a4986476549154715474926052a0425042a9614051)) = box36647_9_gram565_run8 := by decide +kernel

private def box36647_9_gram565_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram565_run8.bind (run row36647Orientation.signs 8 0xa075a765a08470838073a0628742804260a1821082a980a992a672a57065a0849864807374928742a042704290a1a7917691a9614051804182a981a992a686a498647654))).map Grid.toRows)
private def box36647_9_gram565_run16 : Option (Grid 11) := box36647_9_gram565_run16Rows.map Grid.ofRows
private theorem box36647_9_gram565_run16_eq : (box36647_9_gram565_run8.bind (run row36647Orientation.signs 8 0xa075a765a08470838073a0628742804260a1821082a980a992a672a57065a0849864807374928742a042704290a1a7917691a9614051804182a981a992a686a498647654)) = box36647_9_gram565_run16 := by decide +kernel

private def box36647_9_gram565_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram565_run16.bind (run row36647Orientation.signs 8 0xa075a765a08470838073a0628742804260a1821082a980a992a672a57065a0849864807374928742a042704290a1a7917691a961))).map Grid.toRows)
private def box36647_9_gram565_run24 : Option (Grid 11) := box36647_9_gram565_run24Rows.map Grid.ofRows
private theorem box36647_9_gram565_run24_eq : (box36647_9_gram565_run16.bind (run row36647Orientation.signs 8 0xa075a765a08470838073a0628742804260a1821082a980a992a672a57065a0849864807374928742a042704290a1a7917691a961)) = box36647_9_gram565_run24 := by decide +kernel

private def box36647_9_gram565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram565_run24.bind (run row36647Orientation.signs 8 0xa075a765a08470838073a0628742804260a1821082a980a992a672a57065a08498648073))).map Grid.toRows)
private def box36647_9_gram565_run32 : Option (Grid 11) := box36647_9_gram565_run32Rows.map Grid.ofRows
private theorem box36647_9_gram565_run32_eq : (box36647_9_gram565_run24.bind (run row36647Orientation.signs 8 0xa075a765a08470838073a0628742804260a1821082a980a992a672a57065a08498648073)) = box36647_9_gram565_run32 := by decide +kernel

private def box36647_9_gram565_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram565_run32.bind (run row36647Orientation.signs 8 0xa075a765a08470838073a0628742804260a18210))).map Grid.toRows)
private def box36647_9_gram565_run40 : Option (Grid 11) := box36647_9_gram565_run40Rows.map Grid.ofRows
private theorem box36647_9_gram565_run40_eq : (box36647_9_gram565_run32.bind (run row36647Orientation.signs 8 0xa075a765a08470838073a0628742804260a18210)) = box36647_9_gram565_run40 := by decide +kernel

private def box36647_9_gram565_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram565_run40.bind (run row36647Orientation.signs 2 0xa075a765))).map Grid.toRows)
private def box36647_9_gram565_run48 : Option (Grid 11) := box36647_9_gram565_run48Rows.map Grid.ofRows
private theorem box36647_9_gram565_run48_eq : (box36647_9_gram565_run40.bind (run row36647Orientation.signs 2 0xa075a765)) = box36647_9_gram565_run48 := by decide +kernel

private theorem box36647_9_gram565_run : box36647_9_gram564_left.bind (run row36647Orientation.signs 50 0xa075a765a08470838073a0628742804260a1821082a980a992a672a57065a0849864807374928742a042704290a1a7917691a9614051804182a981a992a686a4986476549154715474926052a0425042a961405150217495a465a1652165869495646154) = box36647_9_gram565_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0xa075a765a08470838073a0628742804260a1821082a980a992a672a57065a0849864807374928742a042704290a1a7917691a9614051804182a981a992a686a4986476549154715474926052a0425042a961405150217495a465a1652165869495646154 box36647_9_gram565_run0_eq (run_from_eq row36647Orientation.signs 8 34 0xa075a765a08470838073a0628742804260a1821082a980a992a672a57065a0849864807374928742a042704290a1a7917691a9614051804182a981a992a686a4986476549154715474926052a0425042a9614051 box36647_9_gram565_run8_eq (run_from_eq row36647Orientation.signs 8 26 0xa075a765a08470838073a0628742804260a1821082a980a992a672a57065a0849864807374928742a042704290a1a7917691a9614051804182a981a992a686a498647654 box36647_9_gram565_run16_eq (run_from_eq row36647Orientation.signs 8 18 0xa075a765a08470838073a0628742804260a1821082a980a992a672a57065a0849864807374928742a042704290a1a7917691a961 box36647_9_gram565_run24_eq (run_from_eq row36647Orientation.signs 8 10 0xa075a765a08470838073a0628742804260a1821082a980a992a672a57065a08498648073 box36647_9_gram565_run32_eq (run_from_eq row36647Orientation.signs 8 2 0xa075a765a08470838073a0628742804260a18210 box36647_9_gram565_run40_eq (box36647_9_gram565_run48_eq))))))

def box36647_9_gram565 : Tree 11 := .close 50 0xa075a765a08470838073a0628742804260a1821082a980a992a672a57065a0849864807374928742a042704290a1a7917691a9614051804182a981a992a686a4986476549154715474926052a0425042a961405150217495a465a1652165869495646154
private theorem box36647_9_gram565_checked : box36647_9_gram565.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram564_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram565_run (by decide +kernel)

private def box36647_9_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram564_right.bind (run row36647Orientation.signs 1 0x5461))).map Grid.toRows)
private def box36647_9_gram566_run0 : Option (Grid 11) := box36647_9_gram566_run0Rows.map Grid.ofRows
private theorem box36647_9_gram566_run0_eq : (box36647_9_gram564_right.bind (run row36647Orientation.signs 1 0x5461)) = box36647_9_gram566_run0 := by decide +kernel

private theorem box36647_9_gram566_run : box36647_9_gram564_right.bind (run row36647Orientation.signs 1 0x5461) = box36647_9_gram566_run0 :=
  box36647_9_gram566_run0_eq

def box36647_9_gram566 : Tree 11 := .close 1 0x5461
private theorem box36647_9_gram566_checked : box36647_9_gram566.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram564_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram566_run (by decide +kernel)

def box36647_9_gram564 : Tree 11 := .split 12 0x92a6a0525042a96140515021a2654265a165216561546152 4 6 (-186220042930043) box36647_9_gram565 box36647_9_gram566
private theorem box36647_9_gram564_checked : box36647_9_gram564.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram562_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram564_run box36647_9_gram564_left_eq box36647_9_gram564_right_eq box36647_9_gram565_checked box36647_9_gram566_checked

def box36647_9_gram562 : Tree 11 := .split 13 0x8254425190515021a96421545042425142a621a6a46561949154 5 6 (60200535394214) box36647_9_gram563 box36647_9_gram564
private theorem box36647_9_gram562_checked : box36647_9_gram562.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram561_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram562_run box36647_9_gram562_left_eq box36647_9_gram562_right_eq box36647_9_gram563_checked box36647_9_gram564_checked

private def box36647_9_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram561_right.bind (run row36647Orientation.signs 8 0x825442512154425121a6615221a6615221a66194915442a6a4659564))).map Grid.toRows)
private def box36647_9_gram567_run0 : Option (Grid 11) := box36647_9_gram567_run0Rows.map Grid.ofRows
private theorem box36647_9_gram567_run0_eq : (box36647_9_gram561_right.bind (run row36647Orientation.signs 8 0x825442512154425121a6615221a6615221a66194915442a6a4659564)) = box36647_9_gram567_run0 := by decide +kernel

private def box36647_9_gram567_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram567_run0.bind (run row36647Orientation.signs 6 0x825442512154425121a66152))).map Grid.toRows)
private def box36647_9_gram567_run8 : Option (Grid 11) := box36647_9_gram567_run8Rows.map Grid.ofRows
private theorem box36647_9_gram567_run8_eq : (box36647_9_gram567_run0.bind (run row36647Orientation.signs 6 0x825442512154425121a66152)) = box36647_9_gram567_run8 := by decide +kernel

private theorem box36647_9_gram567_run : box36647_9_gram561_right.bind (run row36647Orientation.signs 14 0x825442512154425121a6615221a6615221a66194915442a6a4659564) = box36647_9_gram567_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x825442512154425121a6615221a6615221a66194915442a6a4659564 box36647_9_gram567_run0_eq (box36647_9_gram567_run8_eq)

private def box36647_9_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram567_run8 0 0 5 6 (60200535394214) false).map Grid.toRows)
private def box36647_9_gram567_left : Option (Grid 11) := box36647_9_gram567_leftRows.map Grid.ofRows
private theorem box36647_9_gram567_left_eq : splitChild? row36647Orientation.signs box36647_9_gram567_run8 0 0 5 6 (60200535394214) false = box36647_9_gram567_left := by decide +kernel

private def box36647_9_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram567_run8 0 0 5 6 (60200535394214) true).map Grid.toRows)
private def box36647_9_gram567_right : Option (Grid 11) := box36647_9_gram567_rightRows.map Grid.ofRows
private theorem box36647_9_gram567_right_eq : splitChild? row36647Orientation.signs box36647_9_gram567_run8 0 0 5 6 (60200535394214) true = box36647_9_gram567_right := by decide +kernel

private def box36647_9_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram567_left.bind (run row36647Orientation.signs 8 0x40a8a465a0848073a0626052874270424051749250424051502192a682a68694a961a2654265a165216561546152))).map Grid.toRows)
private def box36647_9_gram568_run0 : Option (Grid 11) := box36647_9_gram568_run0Rows.map Grid.ofRows
private theorem box36647_9_gram568_run0_eq : (box36647_9_gram567_left.bind (run row36647Orientation.signs 8 0x40a8a465a0848073a0626052874270424051749250424051502192a682a68694a961a2654265a165216561546152)) = box36647_9_gram568_run0 := by decide +kernel

private def box36647_9_gram568_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram568_run0.bind (run row36647Orientation.signs 8 0x40a8a465a0848073a0626052874270424051749250424051502192a682a6))).map Grid.toRows)
private def box36647_9_gram568_run8 : Option (Grid 11) := box36647_9_gram568_run8Rows.map Grid.ofRows
private theorem box36647_9_gram568_run8_eq : (box36647_9_gram568_run0.bind (run row36647Orientation.signs 8 0x40a8a465a0848073a0626052874270424051749250424051502192a682a6)) = box36647_9_gram568_run8 := by decide +kernel

private def box36647_9_gram568_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram568_run8.bind (run row36647Orientation.signs 7 0x40a8a465a0848073a06260528742))).map Grid.toRows)
private def box36647_9_gram568_run16 : Option (Grid 11) := box36647_9_gram568_run16Rows.map Grid.ofRows
private theorem box36647_9_gram568_run16_eq : (box36647_9_gram568_run8.bind (run row36647Orientation.signs 7 0x40a8a465a0848073a06260528742)) = box36647_9_gram568_run16 := by decide +kernel

private theorem box36647_9_gram568_run : box36647_9_gram567_left.bind (run row36647Orientation.signs 23 0x40a8a465a0848073a0626052874270424051749250424051502192a682a68694a961a2654265a165216561546152) = box36647_9_gram568_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x40a8a465a0848073a0626052874270424051749250424051502192a682a68694a961a2654265a165216561546152 box36647_9_gram568_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x40a8a465a0848073a0626052874270424051749250424051502192a682a6 box36647_9_gram568_run8_eq (box36647_9_gram568_run16_eq))

def box36647_9_gram568 : Tree 11 := .close 23 0x40a8a465a0848073a0626052874270424051749250424051502192a682a68694a961a2654265a165216561546152
private theorem box36647_9_gram568_checked : box36647_9_gram568.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram567_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram568_run (by decide +kernel)

private def box36647_9_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram567_right.bind (run row36647Orientation.signs 8 0x9154956191549561915495619154956191549561915495619154956191549561615461522154426542a6a265))).map Grid.toRows)
private def box36647_9_gram569_run0 : Option (Grid 11) := box36647_9_gram569_run0Rows.map Grid.ofRows
private theorem box36647_9_gram569_run0_eq : (box36647_9_gram567_right.bind (run row36647Orientation.signs 8 0x9154956191549561915495619154956191549561915495619154956191549561615461522154426542a6a265)) = box36647_9_gram569_run0 := by decide +kernel

private def box36647_9_gram569_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram569_run0.bind (run row36647Orientation.signs 8 0x91549561915495619154956191549561915495619154956191549561))).map Grid.toRows)
private def box36647_9_gram569_run8 : Option (Grid 11) := box36647_9_gram569_run8Rows.map Grid.ofRows
private theorem box36647_9_gram569_run8_eq : (box36647_9_gram569_run0.bind (run row36647Orientation.signs 8 0x91549561915495619154956191549561915495619154956191549561)) = box36647_9_gram569_run8 := by decide +kernel

private def box36647_9_gram569_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram569_run8.bind (run row36647Orientation.signs 6 0x915495619154956191549561))).map Grid.toRows)
private def box36647_9_gram569_run16 : Option (Grid 11) := box36647_9_gram569_run16Rows.map Grid.ofRows
private theorem box36647_9_gram569_run16_eq : (box36647_9_gram569_run8.bind (run row36647Orientation.signs 6 0x915495619154956191549561)) = box36647_9_gram569_run16 := by decide +kernel

private theorem box36647_9_gram569_run : box36647_9_gram567_right.bind (run row36647Orientation.signs 22 0x9154956191549561915495619154956191549561915495619154956191549561615461522154426542a6a265) = box36647_9_gram569_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x9154956191549561915495619154956191549561915495619154956191549561615461522154426542a6a265 box36647_9_gram569_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x91549561915495619154956191549561915495619154956191549561 box36647_9_gram569_run8_eq (box36647_9_gram569_run16_eq))

private def box36647_9_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram569_run16 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram569_left : Option (Grid 11) := box36647_9_gram569_leftRows.map Grid.ofRows
private theorem box36647_9_gram569_left_eq : splitChild? row36647Orientation.signs box36647_9_gram569_run16 0 0 4 6 (-185942216481570) false = box36647_9_gram569_left := by decide +kernel

private def box36647_9_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram569_run16 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram569_right : Option (Grid 11) := box36647_9_gram569_rightRows.map Grid.ofRows
private theorem box36647_9_gram569_right_eq : splitChild? row36647Orientation.signs box36647_9_gram569_run16 0 0 4 6 (-185942216481570) true = box36647_9_gram569_right := by decide +kernel

private def box36647_9_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram569_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240517492a062605250424051502182a992a6a4967495a46521659864956486546154a961))).map Grid.toRows)
private def box36647_9_gram570_run0 : Option (Grid 11) := box36647_9_gram570_run0Rows.map Grid.ofRows
private theorem box36647_9_gram570_run0_eq : (box36647_9_gram569_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240517492a062605250424051502182a992a6a4967495a46521659864956486546154a961)) = box36647_9_gram570_run0 := by decide +kernel

private def box36647_9_gram570_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram570_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240517492a062605250424051502182a992a6a496))).map Grid.toRows)
private def box36647_9_gram570_run8 : Option (Grid 11) := box36647_9_gram570_run8Rows.map Grid.ofRows
private theorem box36647_9_gram570_run8_eq : (box36647_9_gram570_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240517492a062605250424051502182a992a6a496)) = box36647_9_gram570_run8 := by decide +kernel

private def box36647_9_gram570_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram570_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240517492))).map Grid.toRows)
private def box36647_9_gram570_run16 : Option (Grid 11) := box36647_9_gram570_run16Rows.map Grid.ofRows
private theorem box36647_9_gram570_run16_eq : (box36647_9_gram570_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240517492)) = box36647_9_gram570_run16 := by decide +kernel

private theorem box36647_9_gram570_run : box36647_9_gram569_left.bind (run row36647Orientation.signs 24 0x40a8a08480738742a042704240517492a062605250424051502182a992a6a4967495a46521659864956486546154a961) = box36647_9_gram570_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x40a8a08480738742a042704240517492a062605250424051502182a992a6a4967495a46521659864956486546154a961 box36647_9_gram570_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x40a8a08480738742a042704240517492a062605250424051502182a992a6a496 box36647_9_gram570_run8_eq (box36647_9_gram570_run16_eq))

def box36647_9_gram570 : Tree 11 := .close 24 0x40a8a08480738742a042704240517492a062605250424051502182a992a6a4967495a46521659864956486546154a961
private theorem box36647_9_gram570_checked : box36647_9_gram570.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram569_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram570_run (by decide +kernel)

private def box36647_9_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram569_right.bind (run row36647Orientation.signs 3 0x516461546542))).map Grid.toRows)
private def box36647_9_gram571_run0 : Option (Grid 11) := box36647_9_gram571_run0Rows.map Grid.ofRows
private theorem box36647_9_gram571_run0_eq : (box36647_9_gram569_right.bind (run row36647Orientation.signs 3 0x516461546542)) = box36647_9_gram571_run0 := by decide +kernel

private theorem box36647_9_gram571_run : box36647_9_gram569_right.bind (run row36647Orientation.signs 3 0x516461546542) = box36647_9_gram571_run0 :=
  box36647_9_gram571_run0_eq

def box36647_9_gram571 : Tree 11 := .close 3 0x516461546542
private theorem box36647_9_gram571_checked : box36647_9_gram571.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram569_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram571_run (by decide +kernel)

def box36647_9_gram569 : Tree 11 := .split 22 0x9154956191549561915495619154956191549561915495619154956191549561615461522154426542a6a265 4 6 (-185942216481570) box36647_9_gram570 box36647_9_gram571
private theorem box36647_9_gram569_checked : box36647_9_gram569.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram567_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram569_run box36647_9_gram569_left_eq box36647_9_gram569_right_eq box36647_9_gram570_checked box36647_9_gram571_checked

def box36647_9_gram567 : Tree 11 := .split 14 0x825442512154425121a6615221a6615221a66194915442a6a4659564 5 6 (60200535394214) box36647_9_gram568 box36647_9_gram569
private theorem box36647_9_gram567_checked : box36647_9_gram567.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram561_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram567_run box36647_9_gram567_left_eq box36647_9_gram567_right_eq box36647_9_gram568_checked box36647_9_gram569_checked

def box36647_9_gram561 : Tree 11 := .split 4 0x82a6a49695648654 4 5 (110497207829156) box36647_9_gram562 box36647_9_gram567
private theorem box36647_9_gram561_checked : box36647_9_gram561.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram560_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram561_run box36647_9_gram561_left_eq box36647_9_gram561_right_eq box36647_9_gram562_checked box36647_9_gram567_checked

private def box36647_9_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram560_right.bind (run row36647Orientation.signs 8 0x54626542425121a642656194915442a6a4659564))).map Grid.toRows)
private def box36647_9_gram572_run0 : Option (Grid 11) := box36647_9_gram572_run0Rows.map Grid.ofRows
private theorem box36647_9_gram572_run0_eq : (box36647_9_gram560_right.bind (run row36647Orientation.signs 8 0x54626542425121a642656194915442a6a4659564)) = box36647_9_gram572_run0 := by decide +kernel

private def box36647_9_gram572_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram572_run0.bind (run row36647Orientation.signs 2 0x54626542))).map Grid.toRows)
private def box36647_9_gram572_run8 : Option (Grid 11) := box36647_9_gram572_run8Rows.map Grid.ofRows
private theorem box36647_9_gram572_run8_eq : (box36647_9_gram572_run0.bind (run row36647Orientation.signs 2 0x54626542)) = box36647_9_gram572_run8 := by decide +kernel

private theorem box36647_9_gram572_run : box36647_9_gram560_right.bind (run row36647Orientation.signs 10 0x54626542425121a642656194915442a6a4659564) = box36647_9_gram572_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x54626542425121a642656194915442a6a4659564 box36647_9_gram572_run0_eq (box36647_9_gram572_run8_eq)

def box36647_9_gram572 : Tree 11 := .close 10 0x54626542425121a642656194915442a6a4659564
private theorem box36647_9_gram572_checked : box36647_9_gram572.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram560_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram572_run (by decide +kernel)

def box36647_9_gram560 : Tree 11 := .split 2 0x61a5a265 4 6 (-173368048372835) box36647_9_gram561 box36647_9_gram572
private theorem box36647_9_gram560_checked : box36647_9_gram560.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram559_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram560_run box36647_9_gram560_left_eq box36647_9_gram560_right_eq box36647_9_gram561_checked box36647_9_gram572_checked

private def box36647_9_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram559_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_9_gram573_run0 : Option (Grid 11) := box36647_9_gram573_run0Rows.map Grid.ofRows
private theorem box36647_9_gram573_run0_eq : (box36647_9_gram559_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_9_gram573_run0 := by decide +kernel

private theorem box36647_9_gram573_run : box36647_9_gram559_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_9_gram573_run0 :=
  box36647_9_gram573_run0_eq

private def box36647_9_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram573_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram573_left : Option (Grid 11) := box36647_9_gram573_leftRows.map Grid.ofRows
private theorem box36647_9_gram573_left_eq : splitChild? row36647Orientation.signs box36647_9_gram573_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram573_left := by decide +kernel

private def box36647_9_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram573_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram573_right : Option (Grid 11) := box36647_9_gram573_rightRows.map Grid.ofRows
private theorem box36647_9_gram573_right_eq : splitChild? row36647Orientation.signs box36647_9_gram573_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram573_right := by decide +kernel

private def box36647_9_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram573_left.bind (run row36647Orientation.signs 2 0x42a6a496))).map Grid.toRows)
private def box36647_9_gram574_run0 : Option (Grid 11) := box36647_9_gram574_run0Rows.map Grid.ofRows
private theorem box36647_9_gram574_run0_eq : (box36647_9_gram573_left.bind (run row36647Orientation.signs 2 0x42a6a496)) = box36647_9_gram574_run0 := by decide +kernel

private theorem box36647_9_gram574_run : box36647_9_gram573_left.bind (run row36647Orientation.signs 2 0x42a6a496) = box36647_9_gram574_run0 :=
  box36647_9_gram574_run0_eq

private def box36647_9_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram574_run0 0 0 4 5 (110497207829156) false).map Grid.toRows)
private def box36647_9_gram574_left : Option (Grid 11) := box36647_9_gram574_leftRows.map Grid.ofRows
private theorem box36647_9_gram574_left_eq : splitChild? row36647Orientation.signs box36647_9_gram574_run0 0 0 4 5 (110497207829156) false = box36647_9_gram574_left := by decide +kernel

private def box36647_9_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram574_run0 0 0 4 5 (110497207829156) true).map Grid.toRows)
private def box36647_9_gram574_right : Option (Grid 11) := box36647_9_gram574_rightRows.map Grid.ofRows
private theorem box36647_9_gram574_right_eq : splitChild? row36647Orientation.signs box36647_9_gram574_run0 0 0 4 5 (110497207829156) true = box36647_9_gram574_right := by decide +kernel

private theorem box36647_9_gram575_run : box36647_9_gram574_left.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram574_left :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram574_left

private def box36647_9_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram574_left 0 0 5 6 (85348871611685) false).map Grid.toRows)
private def box36647_9_gram575_left : Option (Grid 11) := box36647_9_gram575_leftRows.map Grid.ofRows
private theorem box36647_9_gram575_left_eq : splitChild? row36647Orientation.signs box36647_9_gram574_left 0 0 5 6 (85348871611685) false = box36647_9_gram575_left := by decide +kernel

private def box36647_9_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram574_left 0 0 5 6 (85348871611685) true).map Grid.toRows)
private def box36647_9_gram575_right : Option (Grid 11) := box36647_9_gram575_rightRows.map Grid.ofRows
private theorem box36647_9_gram575_right_eq : splitChild? row36647Orientation.signs box36647_9_gram574_left 0 0 5 6 (85348871611685) true = box36647_9_gram575_right := by decide +kernel

private def box36647_9_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram575_left.bind (run row36647Orientation.signs 8 0x915495619154956191549561915495616154615282542154425121a661949154a465a26542659564))).map Grid.toRows)
private def box36647_9_gram576_run0 : Option (Grid 11) := box36647_9_gram576_run0Rows.map Grid.ofRows
private theorem box36647_9_gram576_run0_eq : (box36647_9_gram575_left.bind (run row36647Orientation.signs 8 0x915495619154956191549561915495616154615282542154425121a661949154a465a26542659564)) = box36647_9_gram576_run0 := by decide +kernel

private def box36647_9_gram576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram576_run0.bind (run row36647Orientation.signs 8 0x915495619154956191549561915495616154615282542154))).map Grid.toRows)
private def box36647_9_gram576_run8 : Option (Grid 11) := box36647_9_gram576_run8Rows.map Grid.ofRows
private theorem box36647_9_gram576_run8_eq : (box36647_9_gram576_run0.bind (run row36647Orientation.signs 8 0x915495619154956191549561915495616154615282542154)) = box36647_9_gram576_run8 := by decide +kernel

private def box36647_9_gram576_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram576_run8.bind (run row36647Orientation.signs 4 0x9154956191549561))).map Grid.toRows)
private def box36647_9_gram576_run16 : Option (Grid 11) := box36647_9_gram576_run16Rows.map Grid.ofRows
private theorem box36647_9_gram576_run16_eq : (box36647_9_gram576_run8.bind (run row36647Orientation.signs 4 0x9154956191549561)) = box36647_9_gram576_run16 := by decide +kernel

private theorem box36647_9_gram576_run : box36647_9_gram575_left.bind (run row36647Orientation.signs 20 0x915495619154956191549561915495616154615282542154425121a661949154a465a26542659564) = box36647_9_gram576_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x915495619154956191549561915495616154615282542154425121a661949154a465a26542659564 box36647_9_gram576_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x915495619154956191549561915495616154615282542154 box36647_9_gram576_run8_eq (box36647_9_gram576_run16_eq))

private def box36647_9_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram576_run16 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram576_left : Option (Grid 11) := box36647_9_gram576_leftRows.map Grid.ofRows
private theorem box36647_9_gram576_left_eq : splitChild? row36647Orientation.signs box36647_9_gram576_run16 0 0 4 6 (-185942216481570) false = box36647_9_gram576_left := by decide +kernel

private def box36647_9_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram576_run16 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram576_right : Option (Grid 11) := box36647_9_gram576_rightRows.map Grid.ofRows
private theorem box36647_9_gram576_right_eq : splitChild? row36647Orientation.signs box36647_9_gram576_run16 0 0 4 6 (-185942216481570) true = box36647_9_gram576_right := by decide +kernel

private def box36647_9_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram576_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405142a672a5a7657492a7917691804172a59154a062a45260525042a791a96176514051502181a992a682a674957195a465a165216598649564865491546154a9619561))).map Grid.toRows)
private def box36647_9_gram577_run0 : Option (Grid 11) := box36647_9_gram577_run0Rows.map Grid.ofRows
private theorem box36647_9_gram577_run0_eq : (box36647_9_gram576_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405142a672a5a7657492a7917691804172a59154a062a45260525042a791a96176514051502181a992a682a674957195a465a165216598649564865491546154a9619561)) = box36647_9_gram577_run0 := by decide +kernel

private def box36647_9_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram577_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405142a672a5a7657492a7917691804172a59154a062a45260525042a791a96176514051502181a992a682a674957195a465a165))).map Grid.toRows)
private def box36647_9_gram577_run8 : Option (Grid 11) := box36647_9_gram577_run8Rows.map Grid.ofRows
private theorem box36647_9_gram577_run8_eq : (box36647_9_gram577_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405142a672a5a7657492a7917691804172a59154a062a45260525042a791a96176514051502181a992a682a674957195a465a165)) = box36647_9_gram577_run8 := by decide +kernel

private def box36647_9_gram577_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram577_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405142a672a5a7657492a7917691804172a59154a062a45260525042a791a96176514051))).map Grid.toRows)
private def box36647_9_gram577_run16 : Option (Grid 11) := box36647_9_gram577_run16Rows.map Grid.ofRows
private theorem box36647_9_gram577_run16_eq : (box36647_9_gram577_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405142a672a5a7657492a7917691804172a59154a062a45260525042a791a96176514051)) = box36647_9_gram577_run16 := by decide +kernel

private def box36647_9_gram577_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram577_run16.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405142a672a5a7657492a7917691804172a59154))).map Grid.toRows)
private def box36647_9_gram577_run24 : Option (Grid 11) := box36647_9_gram577_run24Rows.map Grid.ofRows
private theorem box36647_9_gram577_run24_eq : (box36647_9_gram577_run16.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405142a672a5a7657492a7917691804172a59154)) = box36647_9_gram577_run24 := by decide +kernel

private def box36647_9_gram577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram577_run24.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405142a6))).map Grid.toRows)
private def box36647_9_gram577_run32 : Option (Grid 11) := box36647_9_gram577_run32Rows.map Grid.ofRows
private theorem box36647_9_gram577_run32_eq : (box36647_9_gram577_run24.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405142a6)) = box36647_9_gram577_run32 := by decide +kernel

private theorem box36647_9_gram577_run : box36647_9_gram576_left.bind (run row36647Orientation.signs 40 0x40a8a08480738742a0427042405142a672a5a7657492a7917691804172a59154a062a45260525042a791a96176514051502181a992a682a674957195a465a165216598649564865491546154a9619561) = box36647_9_gram577_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x40a8a08480738742a0427042405142a672a5a7657492a7917691804172a59154a062a45260525042a791a96176514051502181a992a682a674957195a465a165216598649564865491546154a9619561 box36647_9_gram577_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x40a8a08480738742a0427042405142a672a5a7657492a7917691804172a59154a062a45260525042a791a96176514051502181a992a682a674957195a465a165 box36647_9_gram577_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x40a8a08480738742a0427042405142a672a5a7657492a7917691804172a59154a062a45260525042a791a96176514051 box36647_9_gram577_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x40a8a08480738742a0427042405142a672a5a7657492a7917691804172a59154 box36647_9_gram577_run24_eq (box36647_9_gram577_run32_eq))))

def box36647_9_gram577 : Tree 11 := .close 40 0x40a8a08480738742a0427042405142a672a5a7657492a7917691804172a59154a062a45260525042a791a96176514051502181a992a682a674957195a465a165216598649564865491546154a9619561
private theorem box36647_9_gram577_checked : box36647_9_gram577.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram576_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram577_run (by decide +kernel)

private def box36647_9_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram576_right.bind (run row36647Orientation.signs 4 0xa654a462a4526542))).map Grid.toRows)
private def box36647_9_gram578_run0 : Option (Grid 11) := box36647_9_gram578_run0Rows.map Grid.ofRows
private theorem box36647_9_gram578_run0_eq : (box36647_9_gram576_right.bind (run row36647Orientation.signs 4 0xa654a462a4526542)) = box36647_9_gram578_run0 := by decide +kernel

private theorem box36647_9_gram578_run : box36647_9_gram576_right.bind (run row36647Orientation.signs 4 0xa654a462a4526542) = box36647_9_gram578_run0 :=
  box36647_9_gram578_run0_eq

def box36647_9_gram578 : Tree 11 := .close 4 0xa654a462a4526542
private theorem box36647_9_gram578_checked : box36647_9_gram578.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram576_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram578_run (by decide +kernel)

def box36647_9_gram576 : Tree 11 := .split 20 0x915495619154956191549561915495616154615282542154425121a661949154a465a26542659564 4 6 (-185942216481570) box36647_9_gram577 box36647_9_gram578
private theorem box36647_9_gram576_checked : box36647_9_gram576.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram575_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram576_run box36647_9_gram576_left_eq box36647_9_gram576_right_eq box36647_9_gram577_checked box36647_9_gram578_checked

private def box36647_9_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram575_right.bind (run row36647Orientation.signs 8 0x81a9a96174517165825471546152a052504274514251716521546152425121a9a96491549276a465a265986495648654))).map Grid.toRows)
private def box36647_9_gram579_run0 : Option (Grid 11) := box36647_9_gram579_run0Rows.map Grid.ofRows
private theorem box36647_9_gram579_run0_eq : (box36647_9_gram575_right.bind (run row36647Orientation.signs 8 0x81a9a96174517165825471546152a052504274514251716521546152425121a9a96491549276a465a265986495648654)) = box36647_9_gram579_run0 := by decide +kernel

private def box36647_9_gram579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram579_run0.bind (run row36647Orientation.signs 8 0x81a9a96174517165825471546152a052504274514251716521546152425121a9))).map Grid.toRows)
private def box36647_9_gram579_run8 : Option (Grid 11) := box36647_9_gram579_run8Rows.map Grid.ofRows
private theorem box36647_9_gram579_run8_eq : (box36647_9_gram579_run0.bind (run row36647Orientation.signs 8 0x81a9a96174517165825471546152a052504274514251716521546152425121a9)) = box36647_9_gram579_run8 := by decide +kernel

private def box36647_9_gram579_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram579_run8.bind (run row36647Orientation.signs 8 0x81a9a96174517165825471546152a052))).map Grid.toRows)
private def box36647_9_gram579_run16 : Option (Grid 11) := box36647_9_gram579_run16Rows.map Grid.ofRows
private theorem box36647_9_gram579_run16_eq : (box36647_9_gram579_run8.bind (run row36647Orientation.signs 8 0x81a9a96174517165825471546152a052)) = box36647_9_gram579_run16 := by decide +kernel

private theorem box36647_9_gram579_run : box36647_9_gram575_right.bind (run row36647Orientation.signs 24 0x81a9a96174517165825471546152a052504274514251716521546152425121a9a96491549276a465a265986495648654) = box36647_9_gram579_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x81a9a96174517165825471546152a052504274514251716521546152425121a9a96491549276a465a265986495648654 box36647_9_gram579_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x81a9a96174517165825471546152a052504274514251716521546152425121a9 box36647_9_gram579_run8_eq (box36647_9_gram579_run16_eq))

private def box36647_9_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram579_run16 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram579_left : Option (Grid 11) := box36647_9_gram579_leftRows.map Grid.ofRows
private theorem box36647_9_gram579_left_eq : splitChild? row36647Orientation.signs box36647_9_gram579_run16 0 0 4 6 (-185942216481570) false = box36647_9_gram579_left := by decide +kernel

private def box36647_9_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram579_run16 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram579_right : Option (Grid 11) := box36647_9_gram579_rightRows.map Grid.ofRows
private theorem box36647_9_gram579_right_eq : splitChild? row36647Orientation.signs box36647_9_gram579_run16 0 0 4 6 (-185942216481570) true = box36647_9_gram579_right := by decide +kernel

private def box36647_9_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram579_left.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a97496927672a598649154a792769292a1a9619561927672a59154a792769292a1a961956172a59154a792a04292a1a9619561405172a59154a792504292a1a791a961956140515021a16521659154615482a642a6a49692767694618495648654))).map Grid.toRows)
private def box36647_9_gram580_run0 : Option (Grid 11) := box36647_9_gram580_run0Rows.map Grid.ofRows
private theorem box36647_9_gram580_run0_eq : (box36647_9_gram579_left.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a97496927672a598649154a792769292a1a9619561927672a59154a792769292a1a961956172a59154a792a04292a1a9619561405172a59154a792504292a1a791a961956140515021a16521659154615482a642a6a49692767694618495648654)) = box36647_9_gram580_run0 := by decide +kernel

private def box36647_9_gram580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram580_run0.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a97496927672a598649154a792769292a1a9619561927672a59154a792769292a1a961956172a59154a792a04292a1a9619561405172a59154a792504292a1a791a961956140515021a165216591546154))).map Grid.toRows)
private def box36647_9_gram580_run8 : Option (Grid 11) := box36647_9_gram580_run8Rows.map Grid.ofRows
private theorem box36647_9_gram580_run8_eq : (box36647_9_gram580_run0.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a97496927672a598649154a792769292a1a9619561927672a59154a792769292a1a961956172a59154a792a04292a1a9619561405172a59154a792504292a1a791a961956140515021a165216591546154)) = box36647_9_gram580_run8 := by decide +kernel

private def box36647_9_gram580_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram580_run8.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a97496927672a598649154a792769292a1a9619561927672a59154a792769292a1a961956172a59154a792a04292a1a9619561405172a59154a792504292a1a791))).map Grid.toRows)
private def box36647_9_gram580_run16 : Option (Grid 11) := box36647_9_gram580_run16Rows.map Grid.ofRows
private theorem box36647_9_gram580_run16_eq : (box36647_9_gram580_run8.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a97496927672a598649154a792769292a1a9619561927672a59154a792769292a1a961956172a59154a792a04292a1a9619561405172a59154a792504292a1a791)) = box36647_9_gram580_run16 := by decide +kernel

private def box36647_9_gram580_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram580_run16.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a97496927672a598649154a792769292a1a9619561927672a59154a792769292a1a961956172a59154a792a04292a1a961))).map Grid.toRows)
private def box36647_9_gram580_run24 : Option (Grid 11) := box36647_9_gram580_run24Rows.map Grid.ofRows
private theorem box36647_9_gram580_run24_eq : (box36647_9_gram580_run16.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a97496927672a598649154a792769292a1a9619561927672a59154a792769292a1a961956172a59154a792a04292a1a961)) = box36647_9_gram580_run24 := by decide +kernel

private def box36647_9_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram580_run24.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a97496927672a598649154a792769292a1a9619561927672a59154a792769292a1))).map Grid.toRows)
private def box36647_9_gram580_run32 : Option (Grid 11) := box36647_9_gram580_run32Rows.map Grid.ofRows
private theorem box36647_9_gram580_run32_eq : (box36647_9_gram580_run24.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a97496927672a598649154a792769292a1a9619561927672a59154a792769292a1)) = box36647_9_gram580_run32 := by decide +kernel

private def box36647_9_gram580_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram580_run32.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a97496927672a598649154a792769292a1))).map Grid.toRows)
private def box36647_9_gram580_run40 : Option (Grid 11) := box36647_9_gram580_run40Rows.map Grid.ofRows
private theorem box36647_9_gram580_run40_eq : (box36647_9_gram580_run32.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a97496927672a598649154a792769292a1)) = box36647_9_gram580_run40 := by decide +kernel

private def box36647_9_gram580_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram580_run40.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a9))).map Grid.toRows)
private def box36647_9_gram580_run48 : Option (Grid 11) := box36647_9_gram580_run48Rows.map Grid.ofRows
private theorem box36647_9_gram580_run48_eq : (box36647_9_gram580_run40.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a9)) = box36647_9_gram580_run48 := by decide +kernel

private def box36647_9_gram580_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram580_run48.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a59154))).map Grid.toRows)
private def box36647_9_gram580_run56 : Option (Grid 11) := box36647_9_gram580_run56Rows.map Grid.ofRows
private theorem box36647_9_gram580_run56_eq : (box36647_9_gram580_run48.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a59154)) = box36647_9_gram580_run56 := by decide +kernel

private def box36647_9_gram580_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram580_run56.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154))).map Grid.toRows)
private def box36647_9_gram580_run64 : Option (Grid 11) := box36647_9_gram580_run64Rows.map Grid.ofRows
private theorem box36647_9_gram580_run64_eq : (box36647_9_gram580_run56.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154)) = box36647_9_gram580_run64 := by decide +kernel

private def box36647_9_gram580_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram580_run64.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a7657654))).map Grid.toRows)
private def box36647_9_gram580_run72 : Option (Grid 11) := box36647_9_gram580_run72Rows.map Grid.ofRows
private theorem box36647_9_gram580_run72_eq : (box36647_9_gram580_run64.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a7657654)) = box36647_9_gram580_run72 := by decide +kernel

private def box36647_9_gram580_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram580_run72.bind (run row36647Orientation.signs 2 0x742040a8))).map Grid.toRows)
private def box36647_9_gram580_run80 : Option (Grid 11) := box36647_9_gram580_run80Rows.map Grid.ofRows
private theorem box36647_9_gram580_run80_eq : (box36647_9_gram580_run72.bind (run row36647Orientation.signs 2 0x742040a8)) = box36647_9_gram580_run80 := by decide +kernel

private theorem box36647_9_gram580_run : box36647_9_gram579_left.bind (run row36647Orientation.signs 82 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a97496927672a598649154a792769292a1a9619561927672a59154a792769292a1a961956172a59154a792a04292a1a9619561405172a59154a792504292a1a791a961956140515021a16521659154615482a642a6a49692767694618495648654) = box36647_9_gram580_run80 :=
  run_from_eq row36647Orientation.signs 8 74 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a97496927672a598649154a792769292a1a9619561927672a59154a792769292a1a961956172a59154a792a04292a1a9619561405172a59154a792504292a1a791a961956140515021a16521659154615482a642a6a49692767694618495648654 box36647_9_gram580_run0_eq (run_from_eq row36647Orientation.signs 8 66 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a97496927672a598649154a792769292a1a9619561927672a59154a792769292a1a961956172a59154a792a04292a1a9619561405172a59154a792504292a1a791a961956140515021a165216591546154 box36647_9_gram580_run8_eq (run_from_eq row36647Orientation.signs 8 58 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a97496927672a598649154a792769292a1a9619561927672a59154a792769292a1a961956172a59154a792a04292a1a9619561405172a59154a792504292a1a791 box36647_9_gram580_run16_eq (run_from_eq row36647Orientation.signs 8 50 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a97496927672a598649154a792769292a1a9619561927672a59154a792769292a1a961956172a59154a792a04292a1a961 box36647_9_gram580_run24_eq (run_from_eq row36647Orientation.signs 8 42 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a97496927672a598649154a792769292a1a9619561927672a59154a792769292a1 box36647_9_gram580_run32_eq (run_from_eq row36647Orientation.signs 8 34 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a97496927672a598649154a792769292a1 box36647_9_gram580_run40_eq (run_from_eq row36647Orientation.signs 8 26 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a9 box36647_9_gram580_run48_eq (run_from_eq row36647Orientation.signs 8 18 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a59154 box36647_9_gram580_run56_eq (run_from_eq row36647Orientation.signs 8 10 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154 box36647_9_gram580_run64_eq (run_from_eq row36647Orientation.signs 8 2 0x742040a8a084708380738742704272a5a7657654 box36647_9_gram580_run72_eq (box36647_9_gram580_run80_eq))))))))))

def box36647_9_gram580 : Tree 11 := .close 82 0x742040a8a084708380738742704272a5a7657654a792749292a1a9617496927672a59154a79292a17691a9619561927672a591547154a792769292a1a9619561804181a97496927672a598649154a792769292a1a9619561927672a59154a792769292a1a961956172a59154a792a04292a1a9619561405172a59154a792504292a1a791a961956140515021a16521659154615482a642a6a49692767694618495648654
private theorem box36647_9_gram580_checked : box36647_9_gram580.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram579_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram580_run (by decide +kernel)

private def box36647_9_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram579_right.bind (run row36647Orientation.signs 3 0x654242a6a465))).map Grid.toRows)
private def box36647_9_gram581_run0 : Option (Grid 11) := box36647_9_gram581_run0Rows.map Grid.ofRows
private theorem box36647_9_gram581_run0_eq : (box36647_9_gram579_right.bind (run row36647Orientation.signs 3 0x654242a6a465)) = box36647_9_gram581_run0 := by decide +kernel

private theorem box36647_9_gram581_run : box36647_9_gram579_right.bind (run row36647Orientation.signs 3 0x654242a6a465) = box36647_9_gram581_run0 :=
  box36647_9_gram581_run0_eq

def box36647_9_gram581 : Tree 11 := .close 3 0x654242a6a465
private theorem box36647_9_gram581_checked : box36647_9_gram581.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram579_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram581_run (by decide +kernel)

def box36647_9_gram579 : Tree 11 := .split 24 0x81a9a96174517165825471546152a052504274514251716521546152425121a9a96491549276a465a265986495648654 4 6 (-185942216481570) box36647_9_gram580 box36647_9_gram581
private theorem box36647_9_gram579_checked : box36647_9_gram579.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram575_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram579_run box36647_9_gram579_left_eq box36647_9_gram579_right_eq box36647_9_gram580_checked box36647_9_gram581_checked

def box36647_9_gram575 : Tree 11 := .split 0 0x0 5 6 (85348871611685) box36647_9_gram576 box36647_9_gram579
private theorem box36647_9_gram575_checked : box36647_9_gram575.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram574_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram575_run box36647_9_gram575_left_eq box36647_9_gram575_right_eq box36647_9_gram576_checked box36647_9_gram579_checked

private def box36647_9_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram574_right.bind (run row36647Orientation.signs 8 0x618481a9a9614051618482546152425181a92154a961425121a66184615281a921a991549276a964986495648654a451))).map Grid.toRows)
private def box36647_9_gram582_run0 : Option (Grid 11) := box36647_9_gram582_run0Rows.map Grid.ofRows
private theorem box36647_9_gram582_run0_eq : (box36647_9_gram574_right.bind (run row36647Orientation.signs 8 0x618481a9a9614051618482546152425181a92154a961425121a66184615281a921a991549276a964986495648654a451)) = box36647_9_gram582_run0 := by decide +kernel

private def box36647_9_gram582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram582_run0.bind (run row36647Orientation.signs 8 0x618481a9a9614051618482546152425181a92154a961425121a66184615281a9))).map Grid.toRows)
private def box36647_9_gram582_run8 : Option (Grid 11) := box36647_9_gram582_run8Rows.map Grid.ofRows
private theorem box36647_9_gram582_run8_eq : (box36647_9_gram582_run0.bind (run row36647Orientation.signs 8 0x618481a9a9614051618482546152425181a92154a961425121a66184615281a9)) = box36647_9_gram582_run8 := by decide +kernel

private def box36647_9_gram582_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram582_run8.bind (run row36647Orientation.signs 8 0x618481a9a96140516184825461524251))).map Grid.toRows)
private def box36647_9_gram582_run16 : Option (Grid 11) := box36647_9_gram582_run16Rows.map Grid.ofRows
private theorem box36647_9_gram582_run16_eq : (box36647_9_gram582_run8.bind (run row36647Orientation.signs 8 0x618481a9a96140516184825461524251)) = box36647_9_gram582_run16 := by decide +kernel

private theorem box36647_9_gram582_run : box36647_9_gram574_right.bind (run row36647Orientation.signs 24 0x618481a9a9614051618482546152425181a92154a961425121a66184615281a921a991549276a964986495648654a451) = box36647_9_gram582_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x618481a9a9614051618482546152425181a92154a961425121a66184615281a921a991549276a964986495648654a451 box36647_9_gram582_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x618481a9a9614051618482546152425181a92154a961425121a66184615281a9 box36647_9_gram582_run8_eq (box36647_9_gram582_run16_eq))

private def box36647_9_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram582_run16 0 0 5 6 (85348871611685) false).map Grid.toRows)
private def box36647_9_gram582_left : Option (Grid 11) := box36647_9_gram582_leftRows.map Grid.ofRows
private theorem box36647_9_gram582_left_eq : splitChild? row36647Orientation.signs box36647_9_gram582_run16 0 0 5 6 (85348871611685) false = box36647_9_gram582_left := by decide +kernel

private def box36647_9_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram582_run16 0 0 5 6 (85348871611685) true).map Grid.toRows)
private def box36647_9_gram582_right : Option (Grid 11) := box36647_9_gram582_rightRows.map Grid.ofRows
private theorem box36647_9_gram582_right_eq : splitChild? row36647Orientation.signs box36647_9_gram582_run16 0 0 5 6 (85348871611685) true = box36647_9_gram582_right := by decide +kernel

private def box36647_9_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram582_left.bind (run row36647Orientation.signs 3 0xa26561529041))).map Grid.toRows)
private def box36647_9_gram583_run0 : Option (Grid 11) := box36647_9_gram583_run0Rows.map Grid.ofRows
private theorem box36647_9_gram583_run0_eq : (box36647_9_gram582_left.bind (run row36647Orientation.signs 3 0xa26561529041)) = box36647_9_gram583_run0 := by decide +kernel

private theorem box36647_9_gram583_run : box36647_9_gram582_left.bind (run row36647Orientation.signs 3 0xa26561529041) = box36647_9_gram583_run0 :=
  box36647_9_gram583_run0_eq

private def box36647_9_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram583_run0 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram583_left : Option (Grid 11) := box36647_9_gram583_leftRows.map Grid.ofRows
private theorem box36647_9_gram583_left_eq : splitChild? row36647Orientation.signs box36647_9_gram583_run0 0 0 4 6 (-185942216481570) false = box36647_9_gram583_left := by decide +kernel

private def box36647_9_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram583_run0 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram583_right : Option (Grid 11) := box36647_9_gram583_rightRows.map Grid.ofRows
private theorem box36647_9_gram583_right_eq : splitChild? row36647Orientation.signs box36647_9_gram583_run0 0 0 4 6 (-185942216481570) true = box36647_9_gram583_right := by decide +kernel

private def box36647_9_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram583_left.bind (run row36647Orientation.signs 8 0x72107154708374927452874280427042405180a982a6749672a5a765a0849864905480738742a0427042504276919561405180417154749286a981a995a692a682a6749672a598645042a7917691a961405192a4769491547154a052502142a6a496a4657465a1652165956486546154))).map Grid.toRows)
private def box36647_9_gram584_run0 : Option (Grid 11) := box36647_9_gram584_run0Rows.map Grid.ofRows
private theorem box36647_9_gram584_run0_eq : (box36647_9_gram583_left.bind (run row36647Orientation.signs 8 0x72107154708374927452874280427042405180a982a6749672a5a765a0849864905480738742a0427042504276919561405180417154749286a981a995a692a682a6749672a598645042a7917691a961405192a4769491547154a052502142a6a496a4657465a1652165956486546154)) = box36647_9_gram584_run0 := by decide +kernel

private def box36647_9_gram584_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram584_run0.bind (run row36647Orientation.signs 8 0x72107154708374927452874280427042405180a982a6749672a5a765a0849864905480738742a0427042504276919561405180417154749286a981a995a692a682a6749672a598645042a7917691a961405192a4769491547154a052502142a6))).map Grid.toRows)
private def box36647_9_gram584_run8 : Option (Grid 11) := box36647_9_gram584_run8Rows.map Grid.ofRows
private theorem box36647_9_gram584_run8_eq : (box36647_9_gram584_run0.bind (run row36647Orientation.signs 8 0x72107154708374927452874280427042405180a982a6749672a5a765a0849864905480738742a0427042504276919561405180417154749286a981a995a692a682a6749672a598645042a7917691a961405192a4769491547154a052502142a6)) = box36647_9_gram584_run8 := by decide +kernel

private def box36647_9_gram584_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram584_run8.bind (run row36647Orientation.signs 8 0x72107154708374927452874280427042405180a982a6749672a5a765a0849864905480738742a0427042504276919561405180417154749286a981a995a692a682a6749672a598645042a7917691a961))).map Grid.toRows)
private def box36647_9_gram584_run16 : Option (Grid 11) := box36647_9_gram584_run16Rows.map Grid.ofRows
private theorem box36647_9_gram584_run16_eq : (box36647_9_gram584_run8.bind (run row36647Orientation.signs 8 0x72107154708374927452874280427042405180a982a6749672a5a765a0849864905480738742a0427042504276919561405180417154749286a981a995a692a682a6749672a598645042a7917691a961)) = box36647_9_gram584_run16 := by decide +kernel

private def box36647_9_gram584_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram584_run16.bind (run row36647Orientation.signs 8 0x72107154708374927452874280427042405180a982a6749672a5a765a0849864905480738742a0427042504276919561405180417154749286a981a995a692a6))).map Grid.toRows)
private def box36647_9_gram584_run24 : Option (Grid 11) := box36647_9_gram584_run24Rows.map Grid.ofRows
private theorem box36647_9_gram584_run24_eq : (box36647_9_gram584_run16.bind (run row36647Orientation.signs 8 0x72107154708374927452874280427042405180a982a6749672a5a765a0849864905480738742a0427042504276919561405180417154749286a981a995a692a6)) = box36647_9_gram584_run24 := by decide +kernel

private def box36647_9_gram584_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram584_run24.bind (run row36647Orientation.signs 8 0x72107154708374927452874280427042405180a982a6749672a5a765a0849864905480738742a0427042504276919561))).map Grid.toRows)
private def box36647_9_gram584_run32 : Option (Grid 11) := box36647_9_gram584_run32Rows.map Grid.ofRows
private theorem box36647_9_gram584_run32_eq : (box36647_9_gram584_run24.bind (run row36647Orientation.signs 8 0x72107154708374927452874280427042405180a982a6749672a5a765a0849864905480738742a0427042504276919561)) = box36647_9_gram584_run32 := by decide +kernel

private def box36647_9_gram584_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram584_run32.bind (run row36647Orientation.signs 8 0x72107154708374927452874280427042405180a982a6749672a5a765a0849864))).map Grid.toRows)
private def box36647_9_gram584_run40 : Option (Grid 11) := box36647_9_gram584_run40Rows.map Grid.ofRows
private theorem box36647_9_gram584_run40_eq : (box36647_9_gram584_run32.bind (run row36647Orientation.signs 8 0x72107154708374927452874280427042405180a982a6749672a5a765a0849864)) = box36647_9_gram584_run40 := by decide +kernel

private def box36647_9_gram584_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram584_run40.bind (run row36647Orientation.signs 8 0x72107154708374927452874280427042))).map Grid.toRows)
private def box36647_9_gram584_run48 : Option (Grid 11) := box36647_9_gram584_run48Rows.map Grid.ofRows
private theorem box36647_9_gram584_run48_eq : (box36647_9_gram584_run40.bind (run row36647Orientation.signs 8 0x72107154708374927452874280427042)) = box36647_9_gram584_run48 := by decide +kernel

private theorem box36647_9_gram584_run : box36647_9_gram583_left.bind (run row36647Orientation.signs 56 0x72107154708374927452874280427042405180a982a6749672a5a765a0849864905480738742a0427042504276919561405180417154749286a981a995a692a682a6749672a598645042a7917691a961405192a4769491547154a052502142a6a496a4657465a1652165956486546154) = box36647_9_gram584_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0x72107154708374927452874280427042405180a982a6749672a5a765a0849864905480738742a0427042504276919561405180417154749286a981a995a692a682a6749672a598645042a7917691a961405192a4769491547154a052502142a6a496a4657465a1652165956486546154 box36647_9_gram584_run0_eq (run_from_eq row36647Orientation.signs 8 40 0x72107154708374927452874280427042405180a982a6749672a5a765a0849864905480738742a0427042504276919561405180417154749286a981a995a692a682a6749672a598645042a7917691a961405192a4769491547154a052502142a6 box36647_9_gram584_run8_eq (run_from_eq row36647Orientation.signs 8 32 0x72107154708374927452874280427042405180a982a6749672a5a765a0849864905480738742a0427042504276919561405180417154749286a981a995a692a682a6749672a598645042a7917691a961 box36647_9_gram584_run16_eq (run_from_eq row36647Orientation.signs 8 24 0x72107154708374927452874280427042405180a982a6749672a5a765a0849864905480738742a0427042504276919561405180417154749286a981a995a692a6 box36647_9_gram584_run24_eq (run_from_eq row36647Orientation.signs 8 16 0x72107154708374927452874280427042405180a982a6749672a5a765a0849864905480738742a0427042504276919561 box36647_9_gram584_run32_eq (run_from_eq row36647Orientation.signs 8 8 0x72107154708374927452874280427042405180a982a6749672a5a765a0849864 box36647_9_gram584_run40_eq (box36647_9_gram584_run48_eq))))))

def box36647_9_gram584 : Tree 11 := .close 56 0x72107154708374927452874280427042405180a982a6749672a5a765a0849864905480738742a0427042504276919561405180417154749286a981a995a692a682a6749672a598645042a7917691a961405192a4769491547154a052502142a6a496a4657465a1652165956486546154
private theorem box36647_9_gram584_checked : box36647_9_gram584.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram583_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram584_run (by decide +kernel)

private def box36647_9_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram583_right.bind (run row36647Orientation.signs 3 0x516464516154))).map Grid.toRows)
private def box36647_9_gram585_run0 : Option (Grid 11) := box36647_9_gram585_run0Rows.map Grid.ofRows
private theorem box36647_9_gram585_run0_eq : (box36647_9_gram583_right.bind (run row36647Orientation.signs 3 0x516464516154)) = box36647_9_gram585_run0 := by decide +kernel

private theorem box36647_9_gram585_run : box36647_9_gram583_right.bind (run row36647Orientation.signs 3 0x516464516154) = box36647_9_gram585_run0 :=
  box36647_9_gram585_run0_eq

def box36647_9_gram585 : Tree 11 := .close 3 0x516464516154
private theorem box36647_9_gram585_checked : box36647_9_gram585.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram583_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram585_run (by decide +kernel)

def box36647_9_gram583 : Tree 11 := .split 3 0xa26561529041 4 6 (-185942216481570) box36647_9_gram584 box36647_9_gram585
private theorem box36647_9_gram583_checked : box36647_9_gram583.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram582_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram583_run box36647_9_gram583_left_eq box36647_9_gram583_right_eq box36647_9_gram584_checked box36647_9_gram585_checked

private def box36647_9_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram582_right.bind (run row36647Orientation.signs 8 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a174964296927672a59154956292a1a7917691a9619561915471549562a0529561749692769154504292a17691a9619561915495629561927692a47694915471549562a45292a1a9619561745182a642a6a2657165618486549154615295619041))).map Grid.toRows)
private def box36647_9_gram586_run0 : Option (Grid 11) := box36647_9_gram586_run0Rows.map Grid.ofRows
private theorem box36647_9_gram586_run0_eq : (box36647_9_gram582_right.bind (run row36647Orientation.signs 8 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a174964296927672a59154956292a1a7917691a9619561915471549562a0529561749692769154504292a17691a9619561915495629561927692a47694915471549562a45292a1a9619561745182a642a6a2657165618486549154615295619041)) = box36647_9_gram586_run0 := by decide +kernel

private def box36647_9_gram586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram586_run0.bind (run row36647Orientation.signs 8 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a174964296927672a59154956292a1a7917691a9619561915471549562a0529561749692769154504292a17691a9619561915495629561927692a47694915471549562a45292a1a9619561745182a642a6))).map Grid.toRows)
private def box36647_9_gram586_run8 : Option (Grid 11) := box36647_9_gram586_run8Rows.map Grid.ofRows
private theorem box36647_9_gram586_run8_eq : (box36647_9_gram586_run0.bind (run row36647Orientation.signs 8 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a174964296927672a59154956292a1a7917691a9619561915471549562a0529561749692769154504292a17691a9619561915495629561927692a47694915471549562a45292a1a9619561745182a642a6)) = box36647_9_gram586_run8 := by decide +kernel

private def box36647_9_gram586_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram586_run8.bind (run row36647Orientation.signs 8 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a174964296927672a59154956292a1a7917691a9619561915471549562a0529561749692769154504292a17691a9619561915495629561927692a4769491547154))).map Grid.toRows)
private def box36647_9_gram586_run16 : Option (Grid 11) := box36647_9_gram586_run16Rows.map Grid.ofRows
private theorem box36647_9_gram586_run16_eq : (box36647_9_gram586_run8.bind (run row36647Orientation.signs 8 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a174964296927672a59154956292a1a7917691a9619561915471549562a0529561749692769154504292a17691a9619561915495629561927692a4769491547154)) = box36647_9_gram586_run16 := by decide +kernel

private def box36647_9_gram586_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram586_run16.bind (run row36647Orientation.signs 8 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a174964296927672a59154956292a1a7917691a9619561915471549562a0529561749692769154504292a17691a9619561))).map Grid.toRows)
private def box36647_9_gram586_run24 : Option (Grid 11) := box36647_9_gram586_run24Rows.map Grid.ofRows
private theorem box36647_9_gram586_run24_eq : (box36647_9_gram586_run16.bind (run row36647Orientation.signs 8 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a174964296927672a59154956292a1a7917691a9619561915471549562a0529561749692769154504292a17691a9619561)) = box36647_9_gram586_run24 := by decide +kernel

private def box36647_9_gram586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram586_run24.bind (run row36647Orientation.signs 8 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a174964296927672a59154956292a1a7917691a9619561915471549562a0529561))).map Grid.toRows)
private def box36647_9_gram586_run32 : Option (Grid 11) := box36647_9_gram586_run32Rows.map Grid.ofRows
private theorem box36647_9_gram586_run32_eq : (box36647_9_gram586_run24.bind (run row36647Orientation.signs 8 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a174964296927672a59154956292a1a7917691a9619561915471549562a0529561)) = box36647_9_gram586_run32 := by decide +kernel

private def box36647_9_gram586_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram586_run32.bind (run row36647Orientation.signs 8 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a174964296927672a59154956292a1a791))).map Grid.toRows)
private def box36647_9_gram586_run40 : Option (Grid 11) := box36647_9_gram586_run40Rows.map Grid.ofRows
private theorem box36647_9_gram586_run40_eq : (box36647_9_gram586_run32.bind (run row36647Orientation.signs 8 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a174964296927672a59154956292a1a791)) = box36647_9_gram586_run40 := by decide +kernel

private def box36647_9_gram586_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram586_run40.bind (run row36647Orientation.signs 8 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a1))).map Grid.toRows)
private def box36647_9_gram586_run48 : Option (Grid 11) := box36647_9_gram586_run48Rows.map Grid.ofRows
private theorem box36647_9_gram586_run48_eq : (box36647_9_gram586_run40.bind (run row36647Orientation.signs 8 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a1)) = box36647_9_gram586_run48 := by decide +kernel

private def box36647_9_gram586_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram586_run48.bind (run row36647Orientation.signs 8 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a961405142969276))).map Grid.toRows)
private def box36647_9_gram586_run56 : Option (Grid 11) := box36647_9_gram586_run56Rows.map Grid.ofRows
private theorem box36647_9_gram586_run56_eq : (box36647_9_gram586_run48.bind (run row36647Orientation.signs 8 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a961405142969276)) = box36647_9_gram586_run56 := by decide +kernel

private def box36647_9_gram586_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram586_run56.bind (run row36647Orientation.signs 8 0x40a8a475a08480737492708280a990a89276a08480739842))).map Grid.toRows)
private def box36647_9_gram586_run64 : Option (Grid 11) := box36647_9_gram586_run64Rows.map Grid.ofRows
private theorem box36647_9_gram586_run64_eq : (box36647_9_gram586_run56.bind (run row36647Orientation.signs 8 0x40a8a475a08480737492708280a990a89276a08480739842)) = box36647_9_gram586_run64 := by decide +kernel

private def box36647_9_gram586_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram586_run64.bind (run row36647Orientation.signs 4 0x40a8a475a0848073))).map Grid.toRows)
private def box36647_9_gram586_run72 : Option (Grid 11) := box36647_9_gram586_run72Rows.map Grid.ofRows
private theorem box36647_9_gram586_run72_eq : (box36647_9_gram586_run64.bind (run row36647Orientation.signs 4 0x40a8a475a0848073)) = box36647_9_gram586_run72 := by decide +kernel

private theorem box36647_9_gram586_run : box36647_9_gram582_right.bind (run row36647Orientation.signs 76 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a174964296927672a59154956292a1a7917691a9619561915471549562a0529561749692769154504292a17691a9619561915495629561927692a47694915471549562a45292a1a9619561745182a642a6a2657165618486549154615295619041) = box36647_9_gram586_run72 :=
  run_from_eq row36647Orientation.signs 8 68 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a174964296927672a59154956292a1a7917691a9619561915471549562a0529561749692769154504292a17691a9619561915495629561927692a47694915471549562a45292a1a9619561745182a642a6a2657165618486549154615295619041 box36647_9_gram586_run0_eq (run_from_eq row36647Orientation.signs 8 60 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a174964296927672a59154956292a1a7917691a9619561915471549562a0529561749692769154504292a17691a9619561915495629561927692a47694915471549562a45292a1a9619561745182a642a6 box36647_9_gram586_run8_eq (run_from_eq row36647Orientation.signs 8 52 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a174964296927672a59154956292a1a7917691a9619561915471549562a0529561749692769154504292a17691a9619561915495629561927692a4769491547154 box36647_9_gram586_run16_eq (run_from_eq row36647Orientation.signs 8 44 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a174964296927672a59154956292a1a7917691a9619561915471549562a0529561749692769154504292a17691a9619561 box36647_9_gram586_run24_eq (run_from_eq row36647Orientation.signs 8 36 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a174964296927672a59154956292a1a7917691a9619561915471549562a0529561 box36647_9_gram586_run32_eq (run_from_eq row36647Orientation.signs 8 28 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a174964296927672a59154956292a1a791 box36647_9_gram586_run40_eq (run_from_eq row36647Orientation.signs 8 20 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a1 box36647_9_gram586_run48_eq (run_from_eq row36647Orientation.signs 8 12 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a961405142969276 box36647_9_gram586_run56_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8a475a08480737492708280a990a89276a08480739842 box36647_9_gram586_run64_eq (box36647_9_gram586_run72_eq)))))))))

def box36647_9_gram586 : Tree 11 := .close 76 0x40a8a475a08480737492708280a990a89276a084807398428742a04270427691a96140514296927672a5a475a765769471547492504292a174964296927672a59154956292a1a7917691a9619561915471549562a0529561749692769154504292a17691a9619561915495629561927692a47694915471549562a45292a1a9619561745182a642a6a2657165618486549154615295619041
private theorem box36647_9_gram586_checked : box36647_9_gram586.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram582_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram586_run (by decide +kernel)

def box36647_9_gram582 : Tree 11 := .split 24 0x618481a9a9614051618482546152425181a92154a961425121a66184615281a921a991549276a964986495648654a451 5 6 (85348871611685) box36647_9_gram583 box36647_9_gram586
private theorem box36647_9_gram582_checked : box36647_9_gram582.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram574_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram582_run box36647_9_gram582_left_eq box36647_9_gram582_right_eq box36647_9_gram583_checked box36647_9_gram586_checked

def box36647_9_gram574 : Tree 11 := .split 2 0x42a6a496 4 5 (110497207829156) box36647_9_gram575 box36647_9_gram582
private theorem box36647_9_gram574_checked : box36647_9_gram574.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram573_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram574_run box36647_9_gram574_left_eq box36647_9_gram574_right_eq box36647_9_gram575_checked box36647_9_gram582_checked

private def box36647_9_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram573_right.bind (run row36647Orientation.signs 1 0x9564))).map Grid.toRows)
private def box36647_9_gram587_run0 : Option (Grid 11) := box36647_9_gram587_run0Rows.map Grid.ofRows
private theorem box36647_9_gram587_run0_eq : (box36647_9_gram573_right.bind (run row36647Orientation.signs 1 0x9564)) = box36647_9_gram587_run0 := by decide +kernel

private theorem box36647_9_gram587_run : box36647_9_gram573_right.bind (run row36647Orientation.signs 1 0x9564) = box36647_9_gram587_run0 :=
  box36647_9_gram587_run0_eq

private def box36647_9_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram587_run0 0 0 4 5 (110497207829156) false).map Grid.toRows)
private def box36647_9_gram587_left : Option (Grid 11) := box36647_9_gram587_leftRows.map Grid.ofRows
private theorem box36647_9_gram587_left_eq : splitChild? row36647Orientation.signs box36647_9_gram587_run0 0 0 4 5 (110497207829156) false = box36647_9_gram587_left := by decide +kernel

private def box36647_9_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram587_run0 0 0 4 5 (110497207829156) true).map Grid.toRows)
private def box36647_9_gram587_right : Option (Grid 11) := box36647_9_gram587_rightRows.map Grid.ofRows
private theorem box36647_9_gram587_right_eq : splitChild? row36647Orientation.signs box36647_9_gram587_run0 0 0 4 5 (110497207829156) true = box36647_9_gram587_right := by decide +kernel

private def box36647_9_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram587_left.bind (run row36647Orientation.signs 6 0x6542425142a621a661949154))).map Grid.toRows)
private def box36647_9_gram588_run0 : Option (Grid 11) := box36647_9_gram588_run0Rows.map Grid.ofRows
private theorem box36647_9_gram588_run0_eq : (box36647_9_gram587_left.bind (run row36647Orientation.signs 6 0x6542425142a621a661949154)) = box36647_9_gram588_run0 := by decide +kernel

private theorem box36647_9_gram588_run : box36647_9_gram587_left.bind (run row36647Orientation.signs 6 0x6542425142a621a661949154) = box36647_9_gram588_run0 :=
  box36647_9_gram588_run0_eq

def box36647_9_gram588 : Tree 11 := .close 6 0x6542425142a621a661949154
private theorem box36647_9_gram588_checked : box36647_9_gram588.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram587_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram588_run (by decide +kernel)

private def box36647_9_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram587_right.bind (run row36647Orientation.signs 8 0x542142a6a465a265215464526542425142a621a6a46561949154))).map Grid.toRows)
private def box36647_9_gram589_run0 : Option (Grid 11) := box36647_9_gram589_run0Rows.map Grid.ofRows
private theorem box36647_9_gram589_run0_eq : (box36647_9_gram587_right.bind (run row36647Orientation.signs 8 0x542142a6a465a265215464526542425142a621a6a46561949154)) = box36647_9_gram589_run0 := by decide +kernel

private def box36647_9_gram589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram589_run0.bind (run row36647Orientation.signs 5 0x542142a6a465a2652154))).map Grid.toRows)
private def box36647_9_gram589_run8 : Option (Grid 11) := box36647_9_gram589_run8Rows.map Grid.ofRows
private theorem box36647_9_gram589_run8_eq : (box36647_9_gram589_run0.bind (run row36647Orientation.signs 5 0x542142a6a465a2652154)) = box36647_9_gram589_run8 := by decide +kernel

private theorem box36647_9_gram589_run : box36647_9_gram587_right.bind (run row36647Orientation.signs 13 0x542142a6a465a265215464526542425142a621a6a46561949154) = box36647_9_gram589_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x542142a6a465a265215464526542425142a621a6a46561949154 box36647_9_gram589_run0_eq (box36647_9_gram589_run8_eq)

def box36647_9_gram589 : Tree 11 := .close 13 0x542142a6a465a265215464526542425142a621a6a46561949154
private theorem box36647_9_gram589_checked : box36647_9_gram589.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram587_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram589_run (by decide +kernel)

def box36647_9_gram587 : Tree 11 := .split 1 0x9564 4 5 (110497207829156) box36647_9_gram588 box36647_9_gram589
private theorem box36647_9_gram587_checked : box36647_9_gram587.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram573_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram587_run box36647_9_gram587_left_eq box36647_9_gram587_right_eq box36647_9_gram588_checked box36647_9_gram589_checked

def box36647_9_gram573 : Tree 11 := .split 1 0xa265 4 6 (-173368048372835) box36647_9_gram574 box36647_9_gram587
private theorem box36647_9_gram573_checked : box36647_9_gram573.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram559_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram573_run box36647_9_gram573_left_eq box36647_9_gram573_right_eq box36647_9_gram574_checked box36647_9_gram587_checked

def box36647_9_gram559 : Tree 11 := .split 0 0x0 5 6 (72774703502950) box36647_9_gram560 box36647_9_gram573
theorem box36647_9_gram559_checked : box36647_9_gram559.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram558_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram559_run box36647_9_gram559_left_eq box36647_9_gram559_right_eq box36647_9_gram560_checked box36647_9_gram573_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
