module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27793 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27793_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27793Pattern row27793Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27793_0_start : Option (Grid 12) := box27793_0_startRows.map Grid.ofRows
private theorem box27793_0_start_eq : (some (angleStart row27793Pattern row27793Cuts (203787883138514, 204157319045446))) = box27793_0_start := by decide +kernel

private def box27793_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_0_start.bind (run row27793Orientation.signs 5 0xa78495a3a09384b1b781))).map Grid.toRows)
private def box27793_0_gram0_run0 : Option (Grid 12) := box27793_0_gram0_run0Rows.map Grid.ofRows
private theorem box27793_0_gram0_run0_eq : (box27793_0_start.bind (run row27793Orientation.signs 5 0xa78495a3a09384b1b781)) = box27793_0_gram0_run0 := by decide +kernel

private theorem box27793_0_gram0_run : box27793_0_start.bind (run row27793Orientation.signs 5 0xa78495a3a09384b1b781) = box27793_0_gram0_run0 :=
  box27793_0_gram0_run0_eq

private def box27793_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_0_gram0_run0 0 0 1 9 (122461523356815) false).map Grid.toRows)
private def box27793_0_gram0_left : Option (Grid 12) := box27793_0_gram0_leftRows.map Grid.ofRows
private theorem box27793_0_gram0_left_eq : splitChild? row27793Orientation.signs box27793_0_gram0_run0 0 0 1 9 (122461523356815) false = box27793_0_gram0_left := by decide +kernel

private def box27793_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_0_gram0_run0 0 0 1 9 (122461523356815) true).map Grid.toRows)
private def box27793_0_gram0_right : Option (Grid 12) := box27793_0_gram0_rightRows.map Grid.ofRows
private theorem box27793_0_gram0_right_eq : splitChild? row27793Orientation.signs box27793_0_gram0_run0 0 0 1 9 (122461523356815) true = box27793_0_gram0_right := by decide +kernel

private def box27793_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_0_gram0_left.bind (run row27793Orientation.signs 5 0x8091a19398b198419831))).map Grid.toRows)
private def box27793_0_gram1_run0 : Option (Grid 12) := box27793_0_gram1_run0Rows.map Grid.ofRows
private theorem box27793_0_gram1_run0_eq : (box27793_0_gram0_left.bind (run row27793Orientation.signs 5 0x8091a19398b198419831)) = box27793_0_gram1_run0 := by decide +kernel

private theorem box27793_0_gram1_run : box27793_0_gram0_left.bind (run row27793Orientation.signs 5 0x8091a19398b198419831) = box27793_0_gram1_run0 :=
  box27793_0_gram1_run0_eq

private def box27793_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_0_gram1_run0 0 0 5 9 (-62094493497427) false).map Grid.toRows)
private def box27793_0_gram1_left : Option (Grid 12) := box27793_0_gram1_leftRows.map Grid.ofRows
private theorem box27793_0_gram1_left_eq : splitChild? row27793Orientation.signs box27793_0_gram1_run0 0 0 5 9 (-62094493497427) false = box27793_0_gram1_left := by decide +kernel

private def box27793_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_0_gram1_run0 0 0 5 9 (-62094493497427) true).map Grid.toRows)
private def box27793_0_gram1_right : Option (Grid 12) := box27793_0_gram1_rightRows.map Grid.ofRows
private theorem box27793_0_gram1_right_eq : splitChild? row27793Orientation.signs box27793_0_gram1_run0 0 0 5 9 (-62094493497427) true = box27793_0_gram1_right := by decide +kernel

private def box27793_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_0_gram1_left.bind (run row27793Orientation.signs 2 0xb365b695))).map Grid.toRows)
private def box27793_0_gram2_run0 : Option (Grid 12) := box27793_0_gram2_run0Rows.map Grid.ofRows
private theorem box27793_0_gram2_run0_eq : (box27793_0_gram1_left.bind (run row27793Orientation.signs 2 0xb365b695)) = box27793_0_gram2_run0 := by decide +kernel

private theorem box27793_0_gram2_run : box27793_0_gram1_left.bind (run row27793Orientation.signs 2 0xb365b695) = box27793_0_gram2_run0 :=
  box27793_0_gram2_run0_eq

private def box27793_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_0_gram2_run0 0 0 1 9 (81613625512499) false).map Grid.toRows)
private def box27793_0_gram2_left : Option (Grid 12) := box27793_0_gram2_leftRows.map Grid.ofRows
private theorem box27793_0_gram2_left_eq : splitChild? row27793Orientation.signs box27793_0_gram2_run0 0 0 1 9 (81613625512499) false = box27793_0_gram2_left := by decide +kernel

private def box27793_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_0_gram2_run0 0 0 1 9 (81613625512499) true).map Grid.toRows)
private def box27793_0_gram2_right : Option (Grid 12) := box27793_0_gram2_rightRows.map Grid.ofRows
private theorem box27793_0_gram2_right_eq : splitChild? row27793Orientation.signs box27793_0_gram2_run0 0 0 1 9 (81613625512499) true = box27793_0_gram2_right := by decide +kernel

private def box27793_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_0_gram2_left.bind (run row27793Orientation.signs 2 0xa7434391))).map Grid.toRows)
private def box27793_0_gram3_run0 : Option (Grid 12) := box27793_0_gram3_run0Rows.map Grid.ofRows
private theorem box27793_0_gram3_run0_eq : (box27793_0_gram2_left.bind (run row27793Orientation.signs 2 0xa7434391)) = box27793_0_gram3_run0 := by decide +kernel

private theorem box27793_0_gram3_run : box27793_0_gram2_left.bind (run row27793Orientation.signs 2 0xa7434391) = box27793_0_gram3_run0 :=
  box27793_0_gram3_run0_eq

def box27793_0_gram3 : Tree 12 := .close 2 0xa7434391
private theorem box27793_0_gram3_checked : box27793_0_gram3.checkToFrom row27793Orientation.signs (fun _ => false) box27793_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27793_0_gram3_run (by decide +kernel)

private def box27793_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_0_gram2_right.bind (run row27793Orientation.signs 2 0xba719031))).map Grid.toRows)
private def box27793_0_gram4_run0 : Option (Grid 12) := box27793_0_gram4_run0Rows.map Grid.ofRows
private theorem box27793_0_gram4_run0_eq : (box27793_0_gram2_right.bind (run row27793Orientation.signs 2 0xba719031)) = box27793_0_gram4_run0 := by decide +kernel

private theorem box27793_0_gram4_run : box27793_0_gram2_right.bind (run row27793Orientation.signs 2 0xba719031) = box27793_0_gram4_run0 :=
  box27793_0_gram4_run0_eq

private def box27793_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_0_gram4_run0 0 0 5 9 (-86336801209185) false).map Grid.toRows)
private def box27793_0_gram4_left : Option (Grid 12) := box27793_0_gram4_leftRows.map Grid.ofRows
private theorem box27793_0_gram4_left_eq : splitChild? row27793Orientation.signs box27793_0_gram4_run0 0 0 5 9 (-86336801209185) false = box27793_0_gram4_left := by decide +kernel

private def box27793_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_0_gram4_run0 0 0 5 9 (-86336801209185) true).map Grid.toRows)
private def box27793_0_gram4_right : Option (Grid 12) := box27793_0_gram4_rightRows.map Grid.ofRows
private theorem box27793_0_gram4_right_eq : splitChild? row27793Orientation.signs box27793_0_gram4_run0 0 0 5 9 (-86336801209185) true = box27793_0_gram4_right := by decide +kernel

private def box27793_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_0_gram4_left.bind (run row27793Orientation.signs 21 0x10636153607276b170919741973163b963a953a960a9a6b5ba95b695b3956195a09571a4a194a9535091))).map Grid.toRows)
private def box27793_0_gram5_run0 : Option (Grid 12) := box27793_0_gram5_run0Rows.map Grid.ofRows
private theorem box27793_0_gram5_run0_eq : (box27793_0_gram4_left.bind (run row27793Orientation.signs 21 0x10636153607276b170919741973163b963a953a960a9a6b5ba95b695b3956195a09571a4a194a9535091)) = box27793_0_gram5_run0 := by decide +kernel

private theorem box27793_0_gram5_run : box27793_0_gram4_left.bind (run row27793Orientation.signs 21 0x10636153607276b170919741973163b963a953a960a9a6b5ba95b695b3956195a09571a4a194a9535091) = box27793_0_gram5_run0 :=
  box27793_0_gram5_run0_eq

def box27793_0_gram5 : Tree 12 := .close 21 0x10636153607276b170919741973163b963a953a960a9a6b5ba95b695b3956195a09571a4a194a9535091
private theorem box27793_0_gram5_checked : box27793_0_gram5.checkToFrom row27793Orientation.signs (fun _ => false) box27793_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box27793_0_gram5_run (by decide +kernel)

private def box27793_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_0_gram4_right.bind (run row27793Orientation.signs 12 0x706260b9b083b395b36598b176b1b1a5ba95b695a1956195))).map Grid.toRows)
private def box27793_0_gram6_run0 : Option (Grid 12) := box27793_0_gram6_run0Rows.map Grid.ofRows
private theorem box27793_0_gram6_run0_eq : (box27793_0_gram4_right.bind (run row27793Orientation.signs 12 0x706260b9b083b395b36598b176b1b1a5ba95b695a1956195)) = box27793_0_gram6_run0 := by decide +kernel

private theorem box27793_0_gram6_run : box27793_0_gram4_right.bind (run row27793Orientation.signs 12 0x706260b9b083b395b36598b176b1b1a5ba95b695a1956195) = box27793_0_gram6_run0 :=
  box27793_0_gram6_run0_eq

private def box27793_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_0_gram6_run0 0 0 1 9 (102037574434657) false).map Grid.toRows)
private def box27793_0_gram6_left : Option (Grid 12) := box27793_0_gram6_leftRows.map Grid.ofRows
private theorem box27793_0_gram6_left_eq : splitChild? row27793Orientation.signs box27793_0_gram6_run0 0 0 1 9 (102037574434657) false = box27793_0_gram6_left := by decide +kernel

private def box27793_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_0_gram6_run0 0 0 1 9 (102037574434657) true).map Grid.toRows)
private def box27793_0_gram6_right : Option (Grid 12) := box27793_0_gram6_rightRows.map Grid.ofRows
private theorem box27793_0_gram6_right_eq : splitChild? row27793Orientation.signs box27793_0_gram6_run0 0 0 1 9 (102037574434657) true = box27793_0_gram6_right := by decide +kernel

private def box27793_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_0_gram6_left.bind (run row27793Orientation.signs 20 0x762060b9b0a870a8a095b06576a3a063a743607273914391a0918091709150919741983197319031))).map Grid.toRows)
private def box27793_0_gram7_run0 : Option (Grid 12) := box27793_0_gram7_run0Rows.map Grid.ofRows
private theorem box27793_0_gram7_run0_eq : (box27793_0_gram6_left.bind (run row27793Orientation.signs 20 0x762060b9b0a870a8a095b06576a3a063a743607273914391a0918091709150919741983197319031)) = box27793_0_gram7_run0 := by decide +kernel

private theorem box27793_0_gram7_run : box27793_0_gram6_left.bind (run row27793Orientation.signs 20 0x762060b9b0a870a8a095b06576a3a063a743607273914391a0918091709150919741983197319031) = box27793_0_gram7_run0 :=
  box27793_0_gram7_run0_eq

def box27793_0_gram7 : Tree 12 := .close 20 0x762060b9b0a870a8a095b06576a3a063a743607273914391a0918091709150919741983197319031
private theorem box27793_0_gram7_checked : box27793_0_gram7.checkToFrom row27793Orientation.signs (fun _ => false) box27793_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box27793_0_gram7_run (by decide +kernel)

private def box27793_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_0_gram6_right.bind (run row27793Orientation.signs 16 0x50a3a0635063607276b170b1b09160a9b1a5a1956195b083a091809150919031))).map Grid.toRows)
private def box27793_0_gram8_run0 : Option (Grid 12) := box27793_0_gram8_run0Rows.map Grid.ofRows
private theorem box27793_0_gram8_run0_eq : (box27793_0_gram6_right.bind (run row27793Orientation.signs 16 0x50a3a0635063607276b170b1b09160a9b1a5a1956195b083a091809150919031)) = box27793_0_gram8_run0 := by decide +kernel

private theorem box27793_0_gram8_run : box27793_0_gram6_right.bind (run row27793Orientation.signs 16 0x50a3a0635063607276b170b1b09160a9b1a5a1956195b083a091809150919031) = box27793_0_gram8_run0 :=
  box27793_0_gram8_run0_eq

def box27793_0_gram8 : Tree 12 := .close 16 0x50a3a0635063607276b170b1b09160a9b1a5a1956195b083a091809150919031
private theorem box27793_0_gram8_checked : box27793_0_gram8.checkToFrom row27793Orientation.signs (fun _ => false) box27793_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box27793_0_gram8_run (by decide +kernel)

def box27793_0_gram6 : Tree 12 := .split 12 0x706260b9b083b395b36598b176b1b1a5ba95b695a1956195 1 9 (102037574434657) box27793_0_gram7 box27793_0_gram8
private theorem box27793_0_gram6_checked : box27793_0_gram6.checkToFrom row27793Orientation.signs (fun _ => false) box27793_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box27793_0_gram6_run box27793_0_gram6_left_eq box27793_0_gram6_right_eq box27793_0_gram7_checked box27793_0_gram8_checked

def box27793_0_gram4 : Tree 12 := .split 2 0xba719031 5 9 (-86336801209185) box27793_0_gram5 box27793_0_gram6
private theorem box27793_0_gram4_checked : box27793_0_gram4.checkToFrom row27793Orientation.signs (fun _ => false) box27793_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27793_0_gram4_run box27793_0_gram4_left_eq box27793_0_gram4_right_eq box27793_0_gram5_checked box27793_0_gram6_checked

def box27793_0_gram2 : Tree 12 := .split 2 0xb365b695 1 9 (81613625512499) box27793_0_gram3 box27793_0_gram4
private theorem box27793_0_gram2_checked : box27793_0_gram2.checkToFrom row27793Orientation.signs (fun _ => false) box27793_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27793_0_gram2_run box27793_0_gram2_left_eq box27793_0_gram2_right_eq box27793_0_gram3_checked box27793_0_gram4_checked

private def box27793_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_0_gram1_right.bind (run row27793Orientation.signs 32 0x50b6509690a350a3b0836083a0636072706286b176b170b1a0918091b031a03163b961b9a3b8a1b8b7a895b6b1a591a5ba95b695b395619571a460a381939183b08398b1a7b1a03163b9a3b8a1b895b6a6b5b1a5ba95b695b395a1b895b6ba95b695b36586b995b6ba96b695a195))).map Grid.toRows)
private def box27793_0_gram9_run0 : Option (Grid 12) := box27793_0_gram9_run0Rows.map Grid.ofRows
private theorem box27793_0_gram9_run0_eq : (box27793_0_gram1_right.bind (run row27793Orientation.signs 32 0x50b6509690a350a3b0836083a0636072706286b176b170b1a0918091b031a03163b961b9a3b8a1b8b7a895b6b1a591a5ba95b695b395619571a460a381939183b08398b1a7b1a03163b9a3b8a1b895b6a6b5b1a5ba95b695b395a1b895b6ba95b695b36586b995b6ba96b695a195)) = box27793_0_gram9_run0 := by decide +kernel

private def box27793_0_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_0_gram9_run0.bind (run row27793Orientation.signs 23 0x50b6509690a350a3b0836083a0636072706286b176b170b1a0918091b031a03163b961b9a3b8a1b8b7a895b6b1a5))).map Grid.toRows)
private def box27793_0_gram9_run32 : Option (Grid 12) := box27793_0_gram9_run32Rows.map Grid.ofRows
private theorem box27793_0_gram9_run32_eq : (box27793_0_gram9_run0.bind (run row27793Orientation.signs 23 0x50b6509690a350a3b0836083a0636072706286b176b170b1a0918091b031a03163b961b9a3b8a1b8b7a895b6b1a5)) = box27793_0_gram9_run32 := by decide +kernel

private theorem box27793_0_gram9_run : box27793_0_gram1_right.bind (run row27793Orientation.signs 55 0x50b6509690a350a3b0836083a0636072706286b176b170b1a0918091b031a03163b961b9a3b8a1b8b7a895b6b1a591a5ba95b695b395619571a460a381939183b08398b1a7b1a03163b9a3b8a1b895b6a6b5b1a5ba95b695b395a1b895b6ba95b695b36586b995b6ba96b695a195) = box27793_0_gram9_run32 :=
  run_from_eq row27793Orientation.signs 32 23 0x50b6509690a350a3b0836083a0636072706286b176b170b1a0918091b031a03163b961b9a3b8a1b8b7a895b6b1a591a5ba95b695b395619571a460a381939183b08398b1a7b1a03163b9a3b8a1b895b6a6b5b1a5ba95b695b395a1b895b6ba95b695b36586b995b6ba96b695a195 box27793_0_gram9_run0_eq (box27793_0_gram9_run32_eq)

def box27793_0_gram9 : Tree 12 := .close 55 0x50b6509690a350a3b0836083a0636072706286b176b170b1a0918091b031a03163b961b9a3b8a1b8b7a895b6b1a591a5ba95b695b395619571a460a381939183b08398b1a7b1a03163b9a3b8a1b895b6a6b5b1a5ba95b695b395a1b895b6ba95b695b36586b995b6ba96b695a195
private theorem box27793_0_gram9_checked : box27793_0_gram9.checkToFrom row27793Orientation.signs (fun _ => false) box27793_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27793_0_gram9_run (by decide +kernel)

def box27793_0_gram1 : Tree 12 := .split 5 0x8091a19398b198419831 5 9 (-62094493497427) box27793_0_gram2 box27793_0_gram9
private theorem box27793_0_gram1_checked : box27793_0_gram1.checkToFrom row27793Orientation.signs (fun _ => false) box27793_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27793_0_gram1_run box27793_0_gram1_left_eq box27793_0_gram1_right_eq box27793_0_gram2_checked box27793_0_gram9_checked

private theorem box27793_0_gram10_run : box27793_0_gram0_right.bind (run row27793Orientation.signs 0 0x0) = box27793_0_gram0_right :=
  run_from_zero row27793Orientation.signs 0 box27793_0_gram0_right

private def box27793_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_0_gram0_right 0 0 5 9 (-62094493497427) false).map Grid.toRows)
private def box27793_0_gram10_left : Option (Grid 12) := box27793_0_gram10_leftRows.map Grid.ofRows
private theorem box27793_0_gram10_left_eq : splitChild? row27793Orientation.signs box27793_0_gram0_right 0 0 5 9 (-62094493497427) false = box27793_0_gram10_left := by decide +kernel

private def box27793_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_0_gram0_right 0 0 5 9 (-62094493497427) true).map Grid.toRows)
private def box27793_0_gram10_right : Option (Grid 12) := box27793_0_gram10_rightRows.map Grid.ofRows
private theorem box27793_0_gram10_right_eq : splitChild? row27793Orientation.signs box27793_0_gram0_right 0 0 5 9 (-62094493497427) true = box27793_0_gram10_right := by decide +kernel

private def box27793_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_0_gram10_left.bind (run row27793Orientation.signs 24 0x6150613050a9a0965096607270b1b065b074607270b1b0656072706270a460a3a05176b1b0915091b695a19561959153))).map Grid.toRows)
private def box27793_0_gram11_run0 : Option (Grid 12) := box27793_0_gram11_run0Rows.map Grid.ofRows
private theorem box27793_0_gram11_run0_eq : (box27793_0_gram10_left.bind (run row27793Orientation.signs 24 0x6150613050a9a0965096607270b1b065b074607270b1b0656072706270a460a3a05176b1b0915091b695a19561959153)) = box27793_0_gram11_run0 := by decide +kernel

private theorem box27793_0_gram11_run : box27793_0_gram10_left.bind (run row27793Orientation.signs 24 0x6150613050a9a0965096607270b1b065b074607270b1b0656072706270a460a3a05176b1b0915091b695a19561959153) = box27793_0_gram11_run0 :=
  box27793_0_gram11_run0_eq

def box27793_0_gram11 : Tree 12 := .close 24 0x6150613050a9a0965096607270b1b065b074607270b1b0656072706270a460a3a05176b1b0915091b695a19561959153
private theorem box27793_0_gram11_checked : box27793_0_gram11.checkToFrom row27793Orientation.signs (fun _ => false) box27793_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box27793_0_gram11_run (by decide +kernel)

private def box27793_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_0_gram10_right.bind (run row27793Orientation.signs 24 0xb710b065b0746072706276b170b1b0915091b0316031b7a895b6b1a5ba95b695b395a1956195b365915395b6ba96b695))).map Grid.toRows)
private def box27793_0_gram12_run0 : Option (Grid 12) := box27793_0_gram12_run0Rows.map Grid.ofRows
private theorem box27793_0_gram12_run0_eq : (box27793_0_gram10_right.bind (run row27793Orientation.signs 24 0xb710b065b0746072706276b170b1b0915091b0316031b7a895b6b1a5ba95b695b395a1956195b365915395b6ba96b695)) = box27793_0_gram12_run0 := by decide +kernel

private theorem box27793_0_gram12_run : box27793_0_gram10_right.bind (run row27793Orientation.signs 24 0xb710b065b0746072706276b170b1b0915091b0316031b7a895b6b1a5ba95b695b395a1956195b365915395b6ba96b695) = box27793_0_gram12_run0 :=
  box27793_0_gram12_run0_eq

def box27793_0_gram12 : Tree 12 := .close 24 0xb710b065b0746072706276b170b1b0915091b0316031b7a895b6b1a5ba95b695b395a1956195b365915395b6ba96b695
private theorem box27793_0_gram12_checked : box27793_0_gram12.checkToFrom row27793Orientation.signs (fun _ => false) box27793_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box27793_0_gram12_run (by decide +kernel)

def box27793_0_gram10 : Tree 12 := .split 0 0x0 5 9 (-62094493497427) box27793_0_gram11 box27793_0_gram12
private theorem box27793_0_gram10_checked : box27793_0_gram10.checkToFrom row27793Orientation.signs (fun _ => false) box27793_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27793_0_gram10_run box27793_0_gram10_left_eq box27793_0_gram10_right_eq box27793_0_gram11_checked box27793_0_gram12_checked

def box27793_0_gram0 : Tree 12 := .split 5 0xa78495a3a09384b1b781 1 9 (122461523356815) box27793_0_gram1 box27793_0_gram10
private theorem box27793_0_gram0_checked : box27793_0_gram0.checkToFrom row27793Orientation.signs (fun _ => false) box27793_0_start = true :=
  Tree.checkToFrom_split_eq box27793_0_gram0_run box27793_0_gram0_left_eq box27793_0_gram0_right_eq box27793_0_gram1_checked box27793_0_gram10_checked

def box27793_0 : CoherenceTree 12 := .box box27793_0_gram0

theorem box27793_0_checked : box27793_0.withAngles row27793Pattern row27793Orientation.signs row27793Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27793Pattern) (s := row27793Orientation.signs) (cuts := row27793Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27793_0_gram0)
    box27793_0_start_eq box27793_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
