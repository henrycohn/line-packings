module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.Bounds

/-! # Gram checks for row 23830 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram97_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_15_gram105_run0 : Option (Grid 12) := box23830_15_gram105_run0Rows.map Grid.ofRows
private theorem box23830_15_gram105_run0_eq : (box23830_15_gram97_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_15_gram105_run0 := by decide +kernel

private theorem box23830_15_gram105_run : box23830_15_gram97_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_15_gram105_run0 :=
  box23830_15_gram105_run0_eq

private def box23830_15_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram105_run0 0 0 0 5 (204326947865867) false).map Grid.toRows)
private def box23830_15_gram105_left : Option (Grid 12) := box23830_15_gram105_leftRows.map Grid.ofRows
private theorem box23830_15_gram105_left_eq : splitChild? row23830Orientation.signs box23830_15_gram105_run0 0 0 0 5 (204326947865867) false = box23830_15_gram105_left := by decide +kernel

private def box23830_15_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram105_run0 0 0 0 5 (204326947865867) true).map Grid.toRows)
private def box23830_15_gram105_right : Option (Grid 12) := box23830_15_gram105_rightRows.map Grid.ofRows
private theorem box23830_15_gram105_right_eq : splitChild? row23830Orientation.signs box23830_15_gram105_run0 0 0 0 5 (204326947865867) true = box23830_15_gram105_right := by decide +kernel

private def box23830_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram105_left.bind (run row23830Orientation.signs 32 0xba40a072a243a372a243a3727385a9649083a243a3727052753264b0b6906490738580b49083a243a372753284328430738580b4ba94a3948253425375328432703294b03210738598b3825342538053b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_15_gram106_run0 : Option (Grid 12) := box23830_15_gram106_run0Rows.map Grid.ofRows
private theorem box23830_15_gram106_run0_eq : (box23830_15_gram105_left.bind (run row23830Orientation.signs 32 0xba40a072a243a372a243a3727385a9649083a243a3727052753264b0b6906490738580b49083a243a372753284328430738580b4ba94a3948253425375328432703294b03210738598b3825342538053b3514351b0514051325021505310)) = box23830_15_gram106_run0 := by decide +kernel

private def box23830_15_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram106_run0.bind (run row23830Orientation.signs 15 0xba40a072a243a372a243a3727385a9649083a243a3727052753264b0b690))).map Grid.toRows)
private def box23830_15_gram106_run32 : Option (Grid 12) := box23830_15_gram106_run32Rows.map Grid.ofRows
private theorem box23830_15_gram106_run32_eq : (box23830_15_gram106_run0.bind (run row23830Orientation.signs 15 0xba40a072a243a372a243a3727385a9649083a243a3727052753264b0b690)) = box23830_15_gram106_run32 := by decide +kernel

private theorem box23830_15_gram106_run : box23830_15_gram105_left.bind (run row23830Orientation.signs 47 0xba40a072a243a372a243a3727385a9649083a243a3727052753264b0b6906490738580b49083a243a372753284328430738580b4ba94a3948253425375328432703294b03210738598b3825342538053b3514351b0514051325021505310) = box23830_15_gram106_run32 :=
  run_from_eq row23830Orientation.signs 32 15 0xba40a072a243a372a243a3727385a9649083a243a3727052753264b0b6906490738580b49083a243a372753284328430738580b4ba94a3948253425375328432703294b03210738598b3825342538053b3514351b0514051325021505310 box23830_15_gram106_run0_eq (box23830_15_gram106_run32_eq)

private def box23830_15_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram106_run32 0 0 1 11 (108711792032715) false).map Grid.toRows)
private def box23830_15_gram106_left : Option (Grid 12) := box23830_15_gram106_leftRows.map Grid.ofRows
private theorem box23830_15_gram106_left_eq : splitChild? row23830Orientation.signs box23830_15_gram106_run32 0 0 1 11 (108711792032715) false = box23830_15_gram106_left := by decide +kernel

private def box23830_15_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram106_run32 0 0 1 11 (108711792032715) true).map Grid.toRows)
private def box23830_15_gram106_right : Option (Grid 12) := box23830_15_gram106_rightRows.map Grid.ofRows
private theorem box23830_15_gram106_right_eq : splitChild? row23830Orientation.signs box23830_15_gram106_run32 0 0 1 11 (108711792032715) true = box23830_15_gram106_right := by decide +kernel

private def box23830_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram106_left.bind (run row23830Orientation.signs 32 0xa960a94060a4a072a2b1a296a1b4a0b4ba60ba40a9409240a0949043a07294b064b0b690a960a243904360b2a372a07294b0b6904253a24390434351405194b0425354b1b251b051))).map Grid.toRows)
private def box23830_15_gram107_run0 : Option (Grid 12) := box23830_15_gram107_run0Rows.map Grid.ofRows
private theorem box23830_15_gram107_run0_eq : (box23830_15_gram106_left.bind (run row23830Orientation.signs 32 0xa960a94060a4a072a2b1a296a1b4a0b4ba60ba40a9409240a0949043a07294b064b0b690a960a243904360b2a372a07294b0b6904253a24390434351405194b0425354b1b251b051)) = box23830_15_gram107_run0 := by decide +kernel

private def box23830_15_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram107_run0.bind (run row23830Orientation.signs 4 0xa960a94060a4a072))).map Grid.toRows)
private def box23830_15_gram107_run32 : Option (Grid 12) := box23830_15_gram107_run32Rows.map Grid.ofRows
private theorem box23830_15_gram107_run32_eq : (box23830_15_gram107_run0.bind (run row23830Orientation.signs 4 0xa960a94060a4a072)) = box23830_15_gram107_run32 := by decide +kernel

private theorem box23830_15_gram107_run : box23830_15_gram106_left.bind (run row23830Orientation.signs 36 0xa960a94060a4a072a2b1a296a1b4a0b4ba60ba40a9409240a0949043a07294b064b0b690a960a243904360b2a372a07294b0b6904253a24390434351405194b0425354b1b251b051) = box23830_15_gram107_run32 :=
  run_from_eq row23830Orientation.signs 32 4 0xa960a94060a4a072a2b1a296a1b4a0b4ba60ba40a9409240a0949043a07294b064b0b690a960a243904360b2a372a07294b0b6904253a24390434351405194b0425354b1b251b051 box23830_15_gram107_run0_eq (box23830_15_gram107_run32_eq)

def box23830_15_gram107 : Tree 12 := .close 36 0xa960a94060a4a072a2b1a296a1b4a0b4ba60ba40a9409240a0949043a07294b064b0b690a960a243904360b2a372a07294b0b6904253a24390434351405194b0425354b1b251b051
private theorem box23830_15_gram107_checked : box23830_15_gram107.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram106_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram107_run (by decide +kernel)

private def box23830_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram106_right.bind (run row23830Orientation.signs 32 0xa94343a2a342a2b1a321a960ba403240a3b842a6a296a875a8b4a5b4a1b4a0b4a394a294a07264b064a0b690ba60a960ba40a94092408430a094a243924360b2a372a07294b0b690a96090834253a24360b2a0b143514051b690ba40a1b480b3425360b254b1b351b251b051))).map Grid.toRows)
private def box23830_15_gram108_run0 : Option (Grid 12) := box23830_15_gram108_run0Rows.map Grid.ofRows
private theorem box23830_15_gram108_run0_eq : (box23830_15_gram106_right.bind (run row23830Orientation.signs 32 0xa94343a2a342a2b1a321a960ba403240a3b842a6a296a875a8b4a5b4a1b4a0b4a394a294a07264b064a0b690ba60a960ba40a94092408430a094a243924360b2a372a07294b0b690a96090834253a24360b2a0b143514051b690ba40a1b480b3425360b254b1b351b251b051)) = box23830_15_gram108_run0 := by decide +kernel

private def box23830_15_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram108_run0.bind (run row23830Orientation.signs 22 0xa94343a2a342a2b1a321a960ba403240a3b842a6a296a875a8b4a5b4a1b4a0b4a394a294a07264b064a0b690))).map Grid.toRows)
private def box23830_15_gram108_run32 : Option (Grid 12) := box23830_15_gram108_run32Rows.map Grid.ofRows
private theorem box23830_15_gram108_run32_eq : (box23830_15_gram108_run0.bind (run row23830Orientation.signs 22 0xa94343a2a342a2b1a321a960ba403240a3b842a6a296a875a8b4a5b4a1b4a0b4a394a294a07264b064a0b690)) = box23830_15_gram108_run32 := by decide +kernel

private theorem box23830_15_gram108_run : box23830_15_gram106_right.bind (run row23830Orientation.signs 54 0xa94343a2a342a2b1a321a960ba403240a3b842a6a296a875a8b4a5b4a1b4a0b4a394a294a07264b064a0b690ba60a960ba40a94092408430a094a243924360b2a372a07294b0b690a96090834253a24360b2a0b143514051b690ba40a1b480b3425360b254b1b351b251b051) = box23830_15_gram108_run32 :=
  run_from_eq row23830Orientation.signs 32 22 0xa94343a2a342a2b1a321a960ba403240a3b842a6a296a875a8b4a5b4a1b4a0b4a394a294a07264b064a0b690ba60a960ba40a94092408430a094a243924360b2a372a07294b0b690a96090834253a24360b2a0b143514051b690ba40a1b480b3425360b254b1b351b251b051 box23830_15_gram108_run0_eq (box23830_15_gram108_run32_eq)

def box23830_15_gram108 : Tree 12 := .close 54 0xa94343a2a342a2b1a321a960ba403240a3b842a6a296a875a8b4a5b4a1b4a0b4a394a294a07264b064a0b690ba60a960ba40a94092408430a094a243924360b2a372a07294b0b690a96090834253a24360b2a0b143514051b690ba40a1b480b3425360b254b1b351b251b051
private theorem box23830_15_gram108_checked : box23830_15_gram108.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram106_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram108_run (by decide +kernel)

def box23830_15_gram106 : Tree 12 := .split 47 0xba40a072a243a372a243a3727385a9649083a243a3727052753264b0b6906490738580b49083a243a372753284328430738580b4ba94a3948253425375328432703294b03210738598b3825342538053b3514351b0514051325021505310 1 11 (108711792032715) box23830_15_gram107 box23830_15_gram108
private theorem box23830_15_gram106_checked : box23830_15_gram106.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram105_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram106_run box23830_15_gram106_left_eq box23830_15_gram106_right_eq box23830_15_gram107_checked box23830_15_gram108_checked

private def box23830_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram105_right.bind (run row23830Orientation.signs 32 0xa372a172a0727385a243a372705275327385ba94753294b090834253a243a3727120321073857185a39498b3425380537032b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_15_gram109_run0 : Option (Grid 12) := box23830_15_gram109_run0Rows.map Grid.ofRows
private theorem box23830_15_gram109_run0_eq : (box23830_15_gram105_right.bind (run row23830Orientation.signs 32 0xa372a172a0727385a243a372705275327385ba94753294b090834253a243a3727120321073857185a39498b3425380537032b3514351b0514051325021505310)) = box23830_15_gram109_run0 := by decide +kernel

private theorem box23830_15_gram109_run : box23830_15_gram105_right.bind (run row23830Orientation.signs 32 0xa372a172a0727385a243a372705275327385ba94753294b090834253a243a3727120321073857185a39498b3425380537032b3514351b0514051325021505310) = box23830_15_gram109_run0 :=
  box23830_15_gram109_run0_eq

private def box23830_15_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram109_run0 0 0 1 11 (108711792032715) false).map Grid.toRows)
private def box23830_15_gram109_left : Option (Grid 12) := box23830_15_gram109_leftRows.map Grid.ofRows
private theorem box23830_15_gram109_left_eq : splitChild? row23830Orientation.signs box23830_15_gram109_run0 0 0 1 11 (108711792032715) false = box23830_15_gram109_left := by decide +kernel

private def box23830_15_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram109_run0 0 0 1 11 (108711792032715) true).map Grid.toRows)
private def box23830_15_gram109_right : Option (Grid 12) := box23830_15_gram109_rightRows.map Grid.ofRows
private theorem box23830_15_gram109_right_eq : splitChild? row23830Orientation.signs box23830_15_gram109_run0 0 0 1 11 (108711792032715) true = box23830_15_gram109_right := by decide +kernel

private def box23830_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram109_left.bind (run row23830Orientation.signs 32 0xa086a87560a4a0948693a543a072634285b164b0b6a064a0b690a960ba40a3b8a875a8b4a3946394a0948153a543a2439043a072604285b194b064b0b6a064a0b690ba60a960ba40a340a2408430a394a09442538153904360b2a07285b194b0b690a96080b4a094a243904360b2a37294b0b690a96032408430738580b442538153a2439043a372a0727052753285b194b03240a96442538153a2439043843285b14351405194b064b0b6904253815354b1b351b251b051))).map Grid.toRows)
private def box23830_15_gram110_run0 : Option (Grid 12) := box23830_15_gram110_run0Rows.map Grid.ofRows
private theorem box23830_15_gram110_run0_eq : (box23830_15_gram109_left.bind (run row23830Orientation.signs 32 0xa086a87560a4a0948693a543a072634285b164b0b6a064a0b690a960ba40a3b8a875a8b4a3946394a0948153a543a2439043a072604285b194b064b0b6a064a0b690ba60a960ba40a340a2408430a394a09442538153904360b2a07285b194b0b690a96080b4a094a243904360b2a37294b0b690a96032408430738580b442538153a2439043a372a0727052753285b194b03240a96442538153a2439043843285b14351405194b064b0b6904253815354b1b351b251b051)) = box23830_15_gram110_run0 := by decide +kernel

private def box23830_15_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram110_run0.bind (run row23830Orientation.signs 32 0xa086a87560a4a0948693a543a072634285b164b0b6a064a0b690a960ba40a3b8a875a8b4a3946394a0948153a543a2439043a072604285b194b064b0b6a064a0b690ba60a960ba40a340a2408430a394a09442538153904360b2a07285b194b0b690a96080b4a094a243904360b2a37294b0b690a9603240))).map Grid.toRows)
private def box23830_15_gram110_run32 : Option (Grid 12) := box23830_15_gram110_run32Rows.map Grid.ofRows
private theorem box23830_15_gram110_run32_eq : (box23830_15_gram110_run0.bind (run row23830Orientation.signs 32 0xa086a87560a4a0948693a543a072634285b164b0b6a064a0b690a960ba40a3b8a875a8b4a3946394a0948153a543a2439043a072604285b194b064b0b6a064a0b690ba60a960ba40a340a2408430a394a09442538153904360b2a07285b194b0b690a96080b4a094a243904360b2a37294b0b690a9603240)) = box23830_15_gram110_run32 := by decide +kernel

private def box23830_15_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram110_run32.bind (run row23830Orientation.signs 28 0xa086a87560a4a0948693a543a072634285b164b0b6a064a0b690a960ba40a3b8a875a8b4a3946394a0948153a543a2439043a072604285b1))).map Grid.toRows)
private def box23830_15_gram110_run64 : Option (Grid 12) := box23830_15_gram110_run64Rows.map Grid.ofRows
private theorem box23830_15_gram110_run64_eq : (box23830_15_gram110_run32.bind (run row23830Orientation.signs 28 0xa086a87560a4a0948693a543a072634285b164b0b6a064a0b690a960ba40a3b8a875a8b4a3946394a0948153a543a2439043a072604285b1)) = box23830_15_gram110_run64 := by decide +kernel

private theorem box23830_15_gram110_run : box23830_15_gram109_left.bind (run row23830Orientation.signs 92 0xa086a87560a4a0948693a543a072634285b164b0b6a064a0b690a960ba40a3b8a875a8b4a3946394a0948153a543a2439043a072604285b194b064b0b6a064a0b690ba60a960ba40a340a2408430a394a09442538153904360b2a07285b194b0b690a96080b4a094a243904360b2a37294b0b690a96032408430738580b442538153a2439043a372a0727052753285b194b03240a96442538153a2439043843285b14351405194b064b0b6904253815354b1b351b251b051) = box23830_15_gram110_run64 :=
  run_from_eq row23830Orientation.signs 32 60 0xa086a87560a4a0948693a543a072634285b164b0b6a064a0b690a960ba40a3b8a875a8b4a3946394a0948153a543a2439043a072604285b194b064b0b6a064a0b690ba60a960ba40a340a2408430a394a09442538153904360b2a07285b194b0b690a96080b4a094a243904360b2a37294b0b690a96032408430738580b442538153a2439043a372a0727052753285b194b03240a96442538153a2439043843285b14351405194b064b0b6904253815354b1b351b251b051 box23830_15_gram110_run0_eq (run_from_eq row23830Orientation.signs 32 28 0xa086a87560a4a0948693a543a072634285b164b0b6a064a0b690a960ba40a3b8a875a8b4a3946394a0948153a543a2439043a072604285b194b064b0b6a064a0b690ba60a960ba40a340a2408430a394a09442538153904360b2a07285b194b0b690a96080b4a094a243904360b2a37294b0b690a9603240 box23830_15_gram110_run32_eq (box23830_15_gram110_run64_eq))

def box23830_15_gram110 : Tree 12 := .close 92 0xa086a87560a4a0948693a543a072634285b164b0b6a064a0b690a960ba40a3b8a875a8b4a3946394a0948153a543a2439043a072604285b194b064b0b6a064a0b690ba60a960ba40a340a2408430a394a09442538153904360b2a07285b194b0b690a96080b4a094a243904360b2a37294b0b690a96032408430738580b442538153a2439043a372a0727052753285b194b03240a96442538153a2439043843285b14351405194b064b0b6904253815354b1b351b251b051
private theorem box23830_15_gram110_checked : box23830_15_gram110.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram109_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram110_run (by decide +kernel)

private def box23830_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram109_right.bind (run row23830Orientation.signs 32 0x60a4a072a240a296a094a960a9409240a094a07294b064b0b690a960a9649083a24360b2a0b143514051b6906490ba40a1b480b3b253425354b1b351b251b051))).map Grid.toRows)
private def box23830_15_gram111_run0 : Option (Grid 12) := box23830_15_gram111_run0Rows.map Grid.ofRows
private theorem box23830_15_gram111_run0_eq : (box23830_15_gram109_right.bind (run row23830Orientation.signs 32 0x60a4a072a240a296a094a960a9409240a094a07294b064b0b690a960a9649083a24360b2a0b143514051b6906490ba40a1b480b3b253425354b1b351b251b051)) = box23830_15_gram111_run0 := by decide +kernel

private theorem box23830_15_gram111_run : box23830_15_gram109_right.bind (run row23830Orientation.signs 32 0x60a4a072a240a296a094a960a9409240a094a07294b064b0b690a960a9649083a24360b2a0b143514051b6906490ba40a1b480b3b253425354b1b351b251b051) = box23830_15_gram111_run0 :=
  box23830_15_gram111_run0_eq

def box23830_15_gram111 : Tree 12 := .close 32 0x60a4a072a240a296a094a960a9409240a094a07294b064b0b690a960a9649083a24360b2a0b143514051b6906490ba40a1b480b3b253425354b1b351b251b051
private theorem box23830_15_gram111_checked : box23830_15_gram111.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram109_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram111_run (by decide +kernel)

def box23830_15_gram109 : Tree 12 := .split 32 0xa372a172a0727385a243a372705275327385ba94753294b090834253a243a3727120321073857185a39498b3425380537032b3514351b0514051325021505310 1 11 (108711792032715) box23830_15_gram110 box23830_15_gram111
private theorem box23830_15_gram109_checked : box23830_15_gram109.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram105_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram109_run box23830_15_gram109_left_eq box23830_15_gram109_right_eq box23830_15_gram110_checked box23830_15_gram111_checked

def box23830_15_gram105 : Tree 12 := .split 1 0x54b1 0 5 (204326947865867) box23830_15_gram106 box23830_15_gram109
theorem box23830_15_gram105_checked : box23830_15_gram105.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram97_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram105_run box23830_15_gram105_left_eq box23830_15_gram105_right_eq box23830_15_gram106_checked box23830_15_gram109_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
