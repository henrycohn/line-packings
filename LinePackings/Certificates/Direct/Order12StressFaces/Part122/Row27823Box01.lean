module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27823 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27823_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27823Pattern row27823Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27823_1_start : Option (Grid 12) := box27823_1_startRows.map Grid.ofRows
private theorem box27823_1_start_eq : (some (angleStart row27823Pattern row27823Cuts (204157319045446, 204526754952379))) = box27823_1_start := by decide +kernel

private def box27823_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_start.bind (run row27823Orientation.signs 10 0x3210215050212150b1a892b5b352b15261529140))).map Grid.toRows)
private def box27823_1_gram0_run0 : Option (Grid 12) := box27823_1_gram0_run0Rows.map Grid.ofRows
private theorem box27823_1_gram0_run0_eq : (box27823_1_start.bind (run row27823Orientation.signs 10 0x3210215050212150b1a892b5b352b15261529140)) = box27823_1_gram0_run0 := by decide +kernel

private theorem box27823_1_gram0_run : box27823_1_start.bind (run row27823Orientation.signs 10 0x3210215050212150b1a892b5b352b15261529140) = box27823_1_gram0_run0 :=
  box27823_1_gram0_run0_eq

private def box27823_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram0_run0 0 0 3 11 (-101562356265758) false).map Grid.toRows)
private def box27823_1_gram0_left : Option (Grid 12) := box27823_1_gram0_leftRows.map Grid.ofRows
private theorem box27823_1_gram0_left_eq : splitChild? row27823Orientation.signs box27823_1_gram0_run0 0 0 3 11 (-101562356265758) false = box27823_1_gram0_left := by decide +kernel

private def box27823_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram0_run0 0 0 3 11 (-101562356265758) true).map Grid.toRows)
private def box27823_1_gram0_right : Option (Grid 12) := box27823_1_gram0_rightRows.map Grid.ofRows
private theorem box27823_1_gram0_right_eq : splitChild? row27823Orientation.signs box27823_1_gram0_run0 0 0 3 11 (-101562356265758) true = box27823_1_gram0_right := by decide +kernel

private def box27823_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram0_left.bind (run row27823Orientation.signs 5 0xa38743b973b8b183b753))).map Grid.toRows)
private def box27823_1_gram1_run0 : Option (Grid 12) := box27823_1_gram1_run0Rows.map Grid.ofRows
private theorem box27823_1_gram1_run0_eq : (box27823_1_gram0_left.bind (run row27823Orientation.signs 5 0xa38743b973b8b183b753)) = box27823_1_gram1_run0 := by decide +kernel

private theorem box27823_1_gram1_run : box27823_1_gram0_left.bind (run row27823Orientation.signs 5 0xa38743b973b8b183b753) = box27823_1_gram1_run0 :=
  box27823_1_gram1_run0_eq

private def box27823_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram1_run0 0 0 1 11 (90255345507617) false).map Grid.toRows)
private def box27823_1_gram1_left : Option (Grid 12) := box27823_1_gram1_leftRows.map Grid.ofRows
private theorem box27823_1_gram1_left_eq : splitChild? row27823Orientation.signs box27823_1_gram1_run0 0 0 1 11 (90255345507617) false = box27823_1_gram1_left := by decide +kernel

private def box27823_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram1_run0 0 0 1 11 (90255345507617) true).map Grid.toRows)
private def box27823_1_gram1_right : Option (Grid 12) := box27823_1_gram1_rightRows.map Grid.ofRows
private theorem box27823_1_gram1_right_eq : splitChild? row27823Orientation.signs box27823_1_gram1_run0 0 0 1 11 (90255345507617) true = box27823_1_gram1_right := by decide +kernel

private theorem box27823_1_gram2_run : box27823_1_gram1_left.bind (run row27823Orientation.signs 0 0x0) = box27823_1_gram1_left :=
  run_from_zero row27823Orientation.signs 0 box27823_1_gram1_left

private def box27823_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram1_left 0 0 3 11 (-145003167283817) false).map Grid.toRows)
private def box27823_1_gram2_left : Option (Grid 12) := box27823_1_gram2_leftRows.map Grid.ofRows
private theorem box27823_1_gram2_left_eq : splitChild? row27823Orientation.signs box27823_1_gram1_left 0 0 3 11 (-145003167283817) false = box27823_1_gram2_left := by decide +kernel

private def box27823_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram1_left 0 0 3 11 (-145003167283817) true).map Grid.toRows)
private def box27823_1_gram2_right : Option (Grid 12) := box27823_1_gram2_rightRows.map Grid.ofRows
private theorem box27823_1_gram2_right_eq : splitChild? row27823Orientation.signs box27823_1_gram1_left 0 0 3 11 (-145003167283817) true = box27823_1_gram2_right := by decide +kernel

private def box27823_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram2_left.bind (run row27823Orientation.signs 32 0x312032a7a394a953a253a387a394a57373b8a387a9b4a394b783b341b49073b8a9b4b783b083b0738073b341b49073b8b783b083b0738073b341b49073b8b783b073b341b041b431403143b973b832b5b493b75343b1))).map Grid.toRows)
private def box27823_1_gram3_run0 : Option (Grid 12) := box27823_1_gram3_run0Rows.map Grid.ofRows
private theorem box27823_1_gram3_run0_eq : (box27823_1_gram2_left.bind (run row27823Orientation.signs 32 0x312032a7a394a953a253a387a394a57373b8a387a9b4a394b783b341b49073b8a9b4b783b083b0738073b341b49073b8b783b083b0738073b341b49073b8b783b073b341b041b431403143b973b832b5b493b75343b1)) = box27823_1_gram3_run0 := by decide +kernel

private def box27823_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram3_run0.bind (run row27823Orientation.signs 11 0x312032a7a394a953a253a387a394a57373b8a387a9b4))).map Grid.toRows)
private def box27823_1_gram3_run32 : Option (Grid 12) := box27823_1_gram3_run32Rows.map Grid.ofRows
private theorem box27823_1_gram3_run32_eq : (box27823_1_gram3_run0.bind (run row27823Orientation.signs 11 0x312032a7a394a953a253a387a394a57373b8a387a9b4)) = box27823_1_gram3_run32 := by decide +kernel

private theorem box27823_1_gram3_run : box27823_1_gram2_left.bind (run row27823Orientation.signs 43 0x312032a7a394a953a253a387a394a57373b8a387a9b4a394b783b341b49073b8a9b4b783b083b0738073b341b49073b8b783b083b0738073b341b49073b8b783b073b341b041b431403143b973b832b5b493b75343b1) = box27823_1_gram3_run32 :=
  run_from_eq row27823Orientation.signs 32 11 0x312032a7a394a953a253a387a394a57373b8a387a9b4a394b783b341b49073b8a9b4b783b083b0738073b341b49073b8b783b083b0738073b341b49073b8b783b073b341b041b431403143b973b832b5b493b75343b1 box27823_1_gram3_run0_eq (box27823_1_gram3_run32_eq)

def box27823_1_gram3 : Tree 12 := .close 43 0x312032a7a394a953a253a387a394a57373b8a387a9b4a394b783b341b49073b8a9b4b783b083b0738073b341b49073b8b783b083b0738073b341b49073b8b783b073b341b041b431403143b973b832b5b493b75343b1
private theorem box27823_1_gram3_checked : box27823_1_gram3.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27823_1_gram3_run (by decide +kernel)

private theorem box27823_1_gram4_run : box27823_1_gram2_right.bind (run row27823Orientation.signs 0 0x0) = box27823_1_gram2_right :=
  run_from_zero row27823Orientation.signs 0 box27823_1_gram2_right

private def box27823_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram2_right 0 0 1 11 (54753503515580) false).map Grid.toRows)
private def box27823_1_gram4_left : Option (Grid 12) := box27823_1_gram4_leftRows.map Grid.ofRows
private theorem box27823_1_gram4_left_eq : splitChild? row27823Orientation.signs box27823_1_gram2_right 0 0 1 11 (54753503515580) false = box27823_1_gram4_left := by decide +kernel

private def box27823_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram2_right 0 0 1 11 (54753503515580) true).map Grid.toRows)
private def box27823_1_gram4_right : Option (Grid 12) := box27823_1_gram4_rightRows.map Grid.ofRows
private theorem box27823_1_gram4_right_eq : splitChild? row27823Orientation.signs box27823_1_gram2_right 0 0 1 11 (54753503515580) true = box27823_1_gram4_right := by decide +kernel

private def box27823_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram4_left.bind (run row27823Orientation.signs 4 0x42515490502121b5))).map Grid.toRows)
private def box27823_1_gram5_run0 : Option (Grid 12) := box27823_1_gram5_run0Rows.map Grid.ofRows
private theorem box27823_1_gram5_run0_eq : (box27823_1_gram4_left.bind (run row27823Orientation.signs 4 0x42515490502121b5)) = box27823_1_gram5_run0 := by decide +kernel

private theorem box27823_1_gram5_run : box27823_1_gram4_left.bind (run row27823Orientation.signs 4 0x42515490502121b5) = box27823_1_gram5_run0 :=
  box27823_1_gram5_run0_eq

private def box27823_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram5_run0 0 0 3 11 (-123282761774788) false).map Grid.toRows)
private def box27823_1_gram5_left : Option (Grid 12) := box27823_1_gram5_leftRows.map Grid.ofRows
private theorem box27823_1_gram5_left_eq : splitChild? row27823Orientation.signs box27823_1_gram5_run0 0 0 3 11 (-123282761774788) false = box27823_1_gram5_left := by decide +kernel

private def box27823_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram5_run0 0 0 3 11 (-123282761774788) true).map Grid.toRows)
private def box27823_1_gram5_right : Option (Grid 12) := box27823_1_gram5_rightRows.map Grid.ofRows
private theorem box27823_1_gram5_right_eq : splitChild? row27823Orientation.signs box27823_1_gram5_run0 0 0 3 11 (-123282761774788) true = box27823_1_gram5_right := by decide +kernel

private def box27823_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram5_left.bind (run row27823Orientation.signs 8 0xb08380939783975343b973b898b3b753))).map Grid.toRows)
private def box27823_1_gram6_run0 : Option (Grid 12) := box27823_1_gram6_run0Rows.map Grid.ofRows
private theorem box27823_1_gram6_run0_eq : (box27823_1_gram5_left.bind (run row27823Orientation.signs 8 0xb08380939783975343b973b898b3b753)) = box27823_1_gram6_run0 := by decide +kernel

private theorem box27823_1_gram6_run : box27823_1_gram5_left.bind (run row27823Orientation.signs 8 0xb08380939783975343b973b898b3b753) = box27823_1_gram6_run0 :=
  box27823_1_gram6_run0_eq

private def box27823_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram6_run0 0 0 1 11 (37002582519561) false).map Grid.toRows)
private def box27823_1_gram6_left : Option (Grid 12) := box27823_1_gram6_leftRows.map Grid.ofRows
private theorem box27823_1_gram6_left_eq : splitChild? row27823Orientation.signs box27823_1_gram6_run0 0 0 1 11 (37002582519561) false = box27823_1_gram6_left := by decide +kernel

private def box27823_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram6_run0 0 0 1 11 (37002582519561) true).map Grid.toRows)
private def box27823_1_gram6_right : Option (Grid 12) := box27823_1_gram6_rightRows.map Grid.ofRows
private theorem box27823_1_gram6_right_eq : splitChild? row27823Orientation.signs box27823_1_gram6_run0 0 0 1 11 (37002582519561) true = box27823_1_gram6_right := by decide +kernel

private def box27823_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram6_left.bind (run row27823Orientation.signs 29 0x432121b0b240321032b942a792b67453925343b142b1a281b251b051502121b0b4907490549053103210709581b354b182b150b1b251b051b031))).map Grid.toRows)
private def box27823_1_gram7_run0 : Option (Grid 12) := box27823_1_gram7_run0Rows.map Grid.ofRows
private theorem box27823_1_gram7_run0_eq : (box27823_1_gram6_left.bind (run row27823Orientation.signs 29 0x432121b0b240321032b942a792b67453925343b142b1a281b251b051502121b0b4907490549053103210709581b354b182b150b1b251b051b031)) = box27823_1_gram7_run0 := by decide +kernel

private theorem box27823_1_gram7_run : box27823_1_gram6_left.bind (run row27823Orientation.signs 29 0x432121b0b240321032b942a792b67453925343b142b1a281b251b051502121b0b4907490549053103210709581b354b182b150b1b251b051b031) = box27823_1_gram7_run0 :=
  box27823_1_gram7_run0_eq

def box27823_1_gram7 : Tree 12 := .close 29 0x432121b0b240321032b942a792b67453925343b142b1a281b251b051502121b0b4907490549053103210709581b354b182b150b1b251b051b031
private theorem box27823_1_gram7_checked : box27823_1_gram7.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box27823_1_gram7_run (by decide +kernel)

private def box27823_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram6_right.bind (run row27823Orientation.signs 17 0x6042642042b660b4b08380b142314031b49064a8b4938493b08384b143b180b1b031))).map Grid.toRows)
private def box27823_1_gram8_run0 : Option (Grid 12) := box27823_1_gram8_run0Rows.map Grid.ofRows
private theorem box27823_1_gram8_run0_eq : (box27823_1_gram6_right.bind (run row27823Orientation.signs 17 0x6042642042b660b4b08380b142314031b49064a8b4938493b08384b143b180b1b031)) = box27823_1_gram8_run0 := by decide +kernel

private theorem box27823_1_gram8_run : box27823_1_gram6_right.bind (run row27823Orientation.signs 17 0x6042642042b660b4b08380b142314031b49064a8b4938493b08384b143b180b1b031) = box27823_1_gram8_run0 :=
  box27823_1_gram8_run0_eq

def box27823_1_gram8 : Tree 12 := .close 17 0x6042642042b660b4b08380b142314031b49064a8b4938493b08384b143b180b1b031
private theorem box27823_1_gram8_checked : box27823_1_gram8.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box27823_1_gram8_run (by decide +kernel)

def box27823_1_gram6 : Tree 12 := .split 8 0xb08380939783975343b973b898b3b753 1 11 (37002582519561) box27823_1_gram7 box27823_1_gram8
private theorem box27823_1_gram6_checked : box27823_1_gram6.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box27823_1_gram6_run box27823_1_gram6_left_eq box27823_1_gram6_right_eq box27823_1_gram7_checked box27823_1_gram8_checked

private def box27823_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram5_right.bind (run row27823Orientation.signs 19 0x21b0b251b051502121b0b251b051b481b031849091b8b08380318193a19491b3849391b898b3))).map Grid.toRows)
private def box27823_1_gram9_run0 : Option (Grid 12) := box27823_1_gram9_run0Rows.map Grid.ofRows
private theorem box27823_1_gram9_run0_eq : (box27823_1_gram5_right.bind (run row27823Orientation.signs 19 0x21b0b251b051502121b0b251b051b481b031849091b8b08380318193a19491b3849391b898b3)) = box27823_1_gram9_run0 := by decide +kernel

private theorem box27823_1_gram9_run : box27823_1_gram5_right.bind (run row27823Orientation.signs 19 0x21b0b251b051502121b0b251b051b481b031849091b8b08380318193a19491b3849391b898b3) = box27823_1_gram9_run0 :=
  box27823_1_gram9_run0_eq

private def box27823_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram9_run0 0 0 1 11 (37002582519561) false).map Grid.toRows)
private def box27823_1_gram9_left : Option (Grid 12) := box27823_1_gram9_leftRows.map Grid.ofRows
private theorem box27823_1_gram9_left_eq : splitChild? row27823Orientation.signs box27823_1_gram9_run0 0 0 1 11 (37002582519561) false = box27823_1_gram9_left := by decide +kernel

private def box27823_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram9_run0 0 0 1 11 (37002582519561) true).map Grid.toRows)
private def box27823_1_gram9_right : Option (Grid 12) := box27823_1_gram9_rightRows.map Grid.ofRows
private theorem box27823_1_gram9_right_eq : splitChild? row27823Orientation.signs box27823_1_gram9_run0 0 0 1 11 (37002582519561) true = box27823_1_gram9_right := by decide +kernel

private def box27823_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram9_left.bind (run row27823Orientation.signs 25 0xa651a521652161b021b0b210521061a8a18661b5a18421b3819365b260b284b150b1a281b251b051b231b0315021b4903210))).map Grid.toRows)
private def box27823_1_gram10_run0 : Option (Grid 12) := box27823_1_gram10_run0Rows.map Grid.ofRows
private theorem box27823_1_gram10_run0_eq : (box27823_1_gram9_left.bind (run row27823Orientation.signs 25 0xa651a521652161b021b0b210521061a8a18661b5a18421b3819365b260b284b150b1a281b251b051b231b0315021b4903210)) = box27823_1_gram10_run0 := by decide +kernel

private theorem box27823_1_gram10_run : box27823_1_gram9_left.bind (run row27823Orientation.signs 25 0xa651a521652161b021b0b210521061a8a18661b5a18421b3819365b260b284b150b1a281b251b051b231b0315021b4903210) = box27823_1_gram10_run0 :=
  box27823_1_gram10_run0_eq

def box27823_1_gram10 : Tree 12 := .close 25 0xa651a521652161b021b0b210521061a8a18661b5a18421b3819365b260b284b150b1a281b251b051b231b0315021b4903210
private theorem box27823_1_gram10_checked : box27823_1_gram10.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box27823_1_gram10_run (by decide +kernel)

private def box27823_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram9_right.bind (run row27823Orientation.signs 9 0xa094a06260b1a981a28191b861a8a18484b1))).map Grid.toRows)
private def box27823_1_gram11_run0 : Option (Grid 12) := box27823_1_gram11_run0Rows.map Grid.ofRows
private theorem box27823_1_gram11_run0_eq : (box27823_1_gram9_right.bind (run row27823Orientation.signs 9 0xa094a06260b1a981a28191b861a8a18484b1)) = box27823_1_gram11_run0 := by decide +kernel

private theorem box27823_1_gram11_run : box27823_1_gram9_right.bind (run row27823Orientation.signs 9 0xa094a06260b1a981a28191b861a8a18484b1) = box27823_1_gram11_run0 :=
  box27823_1_gram11_run0_eq

def box27823_1_gram11 : Tree 12 := .close 9 0xa094a06260b1a981a28191b861a8a18484b1
private theorem box27823_1_gram11_checked : box27823_1_gram11.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box27823_1_gram11_run (by decide +kernel)

def box27823_1_gram9 : Tree 12 := .split 19 0x21b0b251b051502121b0b251b051b481b031849091b8b08380318193a19491b3849391b898b3 1 11 (37002582519561) box27823_1_gram10 box27823_1_gram11
private theorem box27823_1_gram9_checked : box27823_1_gram9.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box27823_1_gram9_run box27823_1_gram9_left_eq box27823_1_gram9_right_eq box27823_1_gram10_checked box27823_1_gram11_checked

def box27823_1_gram5 : Tree 12 := .split 4 0x42515490502121b5 3 11 (-123282761774788) box27823_1_gram6 box27823_1_gram9
private theorem box27823_1_gram5_checked : box27823_1_gram5.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box27823_1_gram5_run box27823_1_gram5_left_eq box27823_1_gram5_right_eq box27823_1_gram6_checked box27823_1_gram9_checked

private def box27823_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram4_right.bind (run row27823Orientation.signs 4 0x84b143b1b041b031))).map Grid.toRows)
private def box27823_1_gram12_run0 : Option (Grid 12) := box27823_1_gram12_run0Rows.map Grid.ofRows
private theorem box27823_1_gram12_run0_eq : (box27823_1_gram4_right.bind (run row27823Orientation.signs 4 0x84b143b1b041b031)) = box27823_1_gram12_run0 := by decide +kernel

private theorem box27823_1_gram12_run : box27823_1_gram4_right.bind (run row27823Orientation.signs 4 0x84b143b1b041b031) = box27823_1_gram12_run0 :=
  box27823_1_gram12_run0_eq

private def box27823_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram12_run0 0 0 3 11 (-123282761774788) false).map Grid.toRows)
private def box27823_1_gram12_left : Option (Grid 12) := box27823_1_gram12_leftRows.map Grid.ofRows
private theorem box27823_1_gram12_left_eq : splitChild? row27823Orientation.signs box27823_1_gram12_run0 0 0 3 11 (-123282761774788) false = box27823_1_gram12_left := by decide +kernel

private def box27823_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram12_run0 0 0 3 11 (-123282761774788) true).map Grid.toRows)
private def box27823_1_gram12_right : Option (Grid 12) := box27823_1_gram12_rightRows.map Grid.ofRows
private theorem box27823_1_gram12_right_eq : splitChild? row27823Orientation.signs box27823_1_gram12_run0 0 0 3 11 (-123282761774788) true = box27823_1_gram12_right := by decide +kernel

private def box27823_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram12_left.bind (run row27823Orientation.signs 14 0x312032a7a394a981a281a1848493827343b973b898b391b3b75343b1))).map Grid.toRows)
private def box27823_1_gram13_run0 : Option (Grid 12) := box27823_1_gram13_run0Rows.map Grid.ofRows
private theorem box27823_1_gram13_run0_eq : (box27823_1_gram12_left.bind (run row27823Orientation.signs 14 0x312032a7a394a981a281a1848493827343b973b898b391b3b75343b1)) = box27823_1_gram13_run0 := by decide +kernel

private theorem box27823_1_gram13_run : box27823_1_gram12_left.bind (run row27823Orientation.signs 14 0x312032a7a394a981a281a1848493827343b973b898b391b3b75343b1) = box27823_1_gram13_run0 :=
  box27823_1_gram13_run0_eq

def box27823_1_gram13 : Tree 12 := .close 14 0x312032a7a394a981a281a1848493827343b973b898b391b3b75343b1
private theorem box27823_1_gram13_checked : box27823_1_gram13.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box27823_1_gram13_run (by decide +kernel)

private def box27823_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram12_right.bind (run row27823Orientation.signs 22 0x60a880a6a06260a8a062a253a394a094a5b1ba81a981a041a184a18660b4618464a88493809398b391b3b493))).map Grid.toRows)
private def box27823_1_gram14_run0 : Option (Grid 12) := box27823_1_gram14_run0Rows.map Grid.ofRows
private theorem box27823_1_gram14_run0_eq : (box27823_1_gram12_right.bind (run row27823Orientation.signs 22 0x60a880a6a06260a8a062a253a394a094a5b1ba81a981a041a184a18660b4618464a88493809398b391b3b493)) = box27823_1_gram14_run0 := by decide +kernel

private theorem box27823_1_gram14_run : box27823_1_gram12_right.bind (run row27823Orientation.signs 22 0x60a880a6a06260a8a062a253a394a094a5b1ba81a981a041a184a18660b4618464a88493809398b391b3b493) = box27823_1_gram14_run0 :=
  box27823_1_gram14_run0_eq

private def box27823_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram14_run0 0 0 1 11 (72504424511598) false).map Grid.toRows)
private def box27823_1_gram14_left : Option (Grid 12) := box27823_1_gram14_leftRows.map Grid.ofRows
private theorem box27823_1_gram14_left_eq : splitChild? row27823Orientation.signs box27823_1_gram14_run0 0 0 1 11 (72504424511598) false = box27823_1_gram14_left := by decide +kernel

private def box27823_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram14_run0 0 0 1 11 (72504424511598) true).map Grid.toRows)
private def box27823_1_gram14_right : Option (Grid 12) := box27823_1_gram14_rightRows.map Grid.ofRows
private theorem box27823_1_gram14_right_eq : splitChild? row27823Orientation.signs box27823_1_gram14_run0 0 0 1 11 (72504424511598) true = box27823_1_gram14_right := by decide +kernel

private def box27823_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram14_left.bind (run row27823Orientation.signs 11 0x913090a4a062403191b860a8a253a062a5b143b1ba81))).map Grid.toRows)
private def box27823_1_gram15_run0 : Option (Grid 12) := box27823_1_gram15_run0Rows.map Grid.ofRows
private theorem box27823_1_gram15_run0_eq : (box27823_1_gram14_left.bind (run row27823Orientation.signs 11 0x913090a4a062403191b860a8a253a062a5b143b1ba81)) = box27823_1_gram15_run0 := by decide +kernel

private theorem box27823_1_gram15_run : box27823_1_gram14_left.bind (run row27823Orientation.signs 11 0x913090a4a062403191b860a8a253a062a5b143b1ba81) = box27823_1_gram15_run0 :=
  box27823_1_gram15_run0_eq

def box27823_1_gram15 : Tree 12 := .close 11 0x913090a4a062403191b860a8a253a062a5b143b1ba81
private theorem box27823_1_gram15_checked : box27823_1_gram15.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box27823_1_gram15_run (by decide +kernel)

private def box27823_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram14_right.bind (run row27823Orientation.signs 17 0xa0949083a06280a1a281403182a660b4a184b4938493a253a062a5b184b143b1b041))).map Grid.toRows)
private def box27823_1_gram16_run0 : Option (Grid 12) := box27823_1_gram16_run0Rows.map Grid.ofRows
private theorem box27823_1_gram16_run0_eq : (box27823_1_gram14_right.bind (run row27823Orientation.signs 17 0xa0949083a06280a1a281403182a660b4a184b4938493a253a062a5b184b143b1b041)) = box27823_1_gram16_run0 := by decide +kernel

private theorem box27823_1_gram16_run : box27823_1_gram14_right.bind (run row27823Orientation.signs 17 0xa0949083a06280a1a281403182a660b4a184b4938493a253a062a5b184b143b1b041) = box27823_1_gram16_run0 :=
  box27823_1_gram16_run0_eq

def box27823_1_gram16 : Tree 12 := .close 17 0xa0949083a06280a1a281403182a660b4a184b4938493a253a062a5b184b143b1b041
private theorem box27823_1_gram16_checked : box27823_1_gram16.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box27823_1_gram16_run (by decide +kernel)

def box27823_1_gram14 : Tree 12 := .split 22 0x60a880a6a06260a8a062a253a394a094a5b1ba81a981a041a184a18660b4618464a88493809398b391b3b493 1 11 (72504424511598) box27823_1_gram15 box27823_1_gram16
private theorem box27823_1_gram14_checked : box27823_1_gram14.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box27823_1_gram14_run box27823_1_gram14_left_eq box27823_1_gram14_right_eq box27823_1_gram15_checked box27823_1_gram16_checked

def box27823_1_gram12 : Tree 12 := .split 4 0x84b143b1b041b031 3 11 (-123282761774788) box27823_1_gram13 box27823_1_gram14
private theorem box27823_1_gram12_checked : box27823_1_gram12.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box27823_1_gram12_run box27823_1_gram12_left_eq box27823_1_gram12_right_eq box27823_1_gram13_checked box27823_1_gram14_checked

def box27823_1_gram4 : Tree 12 := .split 0 0x0 1 11 (54753503515580) box27823_1_gram5 box27823_1_gram12
private theorem box27823_1_gram4_checked : box27823_1_gram4.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27823_1_gram4_run box27823_1_gram4_left_eq box27823_1_gram4_right_eq box27823_1_gram5_checked box27823_1_gram12_checked

def box27823_1_gram2 : Tree 12 := .split 0 0x0 3 11 (-145003167283817) box27823_1_gram3 box27823_1_gram4
private theorem box27823_1_gram2_checked : box27823_1_gram2.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27823_1_gram2_run box27823_1_gram2_left_eq box27823_1_gram2_right_eq box27823_1_gram3_checked box27823_1_gram4_checked

private def box27823_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram1_right.bind (run row27823Orientation.signs 32 0xa940a910a062a2812130321021a782a6a253a372321021a7a394a094a1848493a981a28160b4a18498b3b493849398b19140b310a186a08660b46184b041403164a871b5b4938493914398b184b143b1b031))).map Grid.toRows)
private def box27823_1_gram17_run0 : Option (Grid 12) := box27823_1_gram17_run0Rows.map Grid.ofRows
private theorem box27823_1_gram17_run0_eq : (box27823_1_gram1_right.bind (run row27823Orientation.signs 32 0xa940a910a062a2812130321021a782a6a253a372321021a7a394a094a1848493a981a28160b4a18498b3b493849398b19140b310a186a08660b46184b041403164a871b5b4938493914398b184b143b1b031)) = box27823_1_gram17_run0 := by decide +kernel

private def box27823_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram17_run0.bind (run row27823Orientation.signs 9 0xa940a910a062a2812130321021a782a6a253))).map Grid.toRows)
private def box27823_1_gram17_run32 : Option (Grid 12) := box27823_1_gram17_run32Rows.map Grid.ofRows
private theorem box27823_1_gram17_run32_eq : (box27823_1_gram17_run0.bind (run row27823Orientation.signs 9 0xa940a910a062a2812130321021a782a6a253)) = box27823_1_gram17_run32 := by decide +kernel

private theorem box27823_1_gram17_run : box27823_1_gram1_right.bind (run row27823Orientation.signs 41 0xa940a910a062a2812130321021a782a6a253a372321021a7a394a094a1848493a981a28160b4a18498b3b493849398b19140b310a186a08660b46184b041403164a871b5b4938493914398b184b143b1b031) = box27823_1_gram17_run32 :=
  run_from_eq row27823Orientation.signs 32 9 0xa940a910a062a2812130321021a782a6a253a372321021a7a394a094a1848493a981a28160b4a18498b3b493849398b19140b310a186a08660b46184b041403164a871b5b4938493914398b184b143b1b031 box27823_1_gram17_run0_eq (box27823_1_gram17_run32_eq)

def box27823_1_gram17 : Tree 12 := .close 41 0xa940a910a062a2812130321021a782a6a253a372321021a7a394a094a1848493a981a28160b4a18498b3b493849398b19140b310a186a08660b46184b041403164a871b5b4938493914398b184b143b1b031
private theorem box27823_1_gram17_checked : box27823_1_gram17.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27823_1_gram17_run (by decide +kernel)

def box27823_1_gram1 : Tree 12 := .split 5 0xa38743b973b8b183b753 1 11 (90255345507617) box27823_1_gram2 box27823_1_gram17
private theorem box27823_1_gram1_checked : box27823_1_gram1.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27823_1_gram1_run box27823_1_gram1_left_eq box27823_1_gram1_right_eq box27823_1_gram2_checked box27823_1_gram17_checked

private def box27823_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram0_right.bind (run row27823Orientation.signs 1 0xb093))).map Grid.toRows)
private def box27823_1_gram18_run0 : Option (Grid 12) := box27823_1_gram18_run0Rows.map Grid.ofRows
private theorem box27823_1_gram18_run0_eq : (box27823_1_gram0_right.bind (run row27823Orientation.signs 1 0xb093)) = box27823_1_gram18_run0 := by decide +kernel

private theorem box27823_1_gram18_run : box27823_1_gram0_right.bind (run row27823Orientation.signs 1 0xb093) = box27823_1_gram18_run0 :=
  box27823_1_gram18_run0_eq

private def box27823_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram18_run0 0 0 1 11 (104092640699859) false).map Grid.toRows)
private def box27823_1_gram18_left : Option (Grid 12) := box27823_1_gram18_leftRows.map Grid.ofRows
private theorem box27823_1_gram18_left_eq : splitChild? row27823Orientation.signs box27823_1_gram18_run0 0 0 1 11 (104092640699859) false = box27823_1_gram18_left := by decide +kernel

private def box27823_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram18_run0 0 0 1 11 (104092640699859) true).map Grid.toRows)
private def box27823_1_gram18_right : Option (Grid 12) := box27823_1_gram18_rightRows.map Grid.ofRows
private theorem box27823_1_gram18_right_eq : splitChild? row27823Orientation.signs box27823_1_gram18_run0 0 0 1 11 (104092640699859) true = box27823_1_gram18_right := by decide +kernel

private theorem box27823_1_gram19_run : box27823_1_gram18_left.bind (run row27823Orientation.signs 0 0x0) = box27823_1_gram18_left :=
  run_from_zero row27823Orientation.signs 0 box27823_1_gram18_left

private def box27823_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram18_left 0 0 3 11 (-58121545247699) false).map Grid.toRows)
private def box27823_1_gram19_left : Option (Grid 12) := box27823_1_gram19_leftRows.map Grid.ofRows
private theorem box27823_1_gram19_left_eq : splitChild? row27823Orientation.signs box27823_1_gram18_left 0 0 3 11 (-58121545247699) false = box27823_1_gram19_left := by decide +kernel

private def box27823_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram18_left 0 0 3 11 (-58121545247699) true).map Grid.toRows)
private def box27823_1_gram19_right : Option (Grid 12) := box27823_1_gram19_rightRows.map Grid.ofRows
private theorem box27823_1_gram19_right_eq : splitChild? row27823Orientation.signs box27823_1_gram18_left 0 0 3 11 (-58121545247699) true = box27823_1_gram19_right := by decide +kernel

private def box27823_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram19_left.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_1_gram20_run0 : Option (Grid 12) := box27823_1_gram20_run0Rows.map Grid.ofRows
private theorem box27823_1_gram20_run0_eq : (box27823_1_gram19_left.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_1_gram20_run0 := by decide +kernel

private theorem box27823_1_gram20_run : box27823_1_gram19_left.bind (run row27823Orientation.signs 1 0x98b3) = box27823_1_gram20_run0 :=
  box27823_1_gram20_run0_eq

private def box27823_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram20_run0 0 0 1 11 (61672151111701) false).map Grid.toRows)
private def box27823_1_gram20_left : Option (Grid 12) := box27823_1_gram20_leftRows.map Grid.ofRows
private theorem box27823_1_gram20_left_eq : splitChild? row27823Orientation.signs box27823_1_gram20_run0 0 0 1 11 (61672151111701) false = box27823_1_gram20_left := by decide +kernel

private def box27823_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram20_run0 0 0 1 11 (61672151111701) true).map Grid.toRows)
private def box27823_1_gram20_right : Option (Grid 12) := box27823_1_gram20_rightRows.map Grid.ofRows
private theorem box27823_1_gram20_right_eq : splitChild? row27823Orientation.signs box27823_1_gram20_run0 0 0 1 11 (61672151111701) true = box27823_1_gram20_right := by decide +kernel

private def box27823_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram20_left.bind (run row27823Orientation.signs 32 0x9683925332b1b251502121306320321063b9b152605232b150b1b251b231b0312130321021303210b15232b1b251b2312130321032b1b2512130321032b1b25121303210b15232b1b25121b0b21091b8b251b051b031))).map Grid.toRows)
private def box27823_1_gram21_run0 : Option (Grid 12) := box27823_1_gram21_run0Rows.map Grid.ofRows
private theorem box27823_1_gram21_run0_eq : (box27823_1_gram20_left.bind (run row27823Orientation.signs 32 0x9683925332b1b251502121306320321063b9b152605232b150b1b251b231b0312130321021303210b15232b1b251b2312130321032b1b2512130321032b1b25121303210b15232b1b25121b0b21091b8b251b051b031)) = box27823_1_gram21_run0 := by decide +kernel

private def box27823_1_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram21_run0.bind (run row27823Orientation.signs 11 0x9683925332b1b251502121306320321063b9b1526052))).map Grid.toRows)
private def box27823_1_gram21_run32 : Option (Grid 12) := box27823_1_gram21_run32Rows.map Grid.ofRows
private theorem box27823_1_gram21_run32_eq : (box27823_1_gram21_run0.bind (run row27823Orientation.signs 11 0x9683925332b1b251502121306320321063b9b1526052)) = box27823_1_gram21_run32 := by decide +kernel

private theorem box27823_1_gram21_run : box27823_1_gram20_left.bind (run row27823Orientation.signs 43 0x9683925332b1b251502121306320321063b9b152605232b150b1b251b231b0312130321021303210b15232b1b251b2312130321032b1b2512130321032b1b25121303210b15232b1b25121b0b21091b8b251b051b031) = box27823_1_gram21_run32 :=
  run_from_eq row27823Orientation.signs 32 11 0x9683925332b1b251502121306320321063b9b152605232b150b1b251b231b0312130321021303210b15232b1b251b2312130321032b1b2512130321032b1b25121303210b15232b1b25121b0b21091b8b251b051b031 box27823_1_gram21_run0_eq (box27823_1_gram21_run32_eq)

private def box27823_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram21_run32 0 0 3 11 (-79841950756729) false).map Grid.toRows)
private def box27823_1_gram21_left : Option (Grid 12) := box27823_1_gram21_leftRows.map Grid.ofRows
private theorem box27823_1_gram21_left_eq : splitChild? row27823Orientation.signs box27823_1_gram21_run32 0 0 3 11 (-79841950756729) false = box27823_1_gram21_left := by decide +kernel

private def box27823_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram21_run32 0 0 3 11 (-79841950756729) true).map Grid.toRows)
private def box27823_1_gram21_right : Option (Grid 12) := box27823_1_gram21_rightRows.map Grid.ofRows
private theorem box27823_1_gram21_right_eq : splitChild? row27823Orientation.signs box27823_1_gram21_run32 0 0 3 11 (-79841950756729) true = box27823_1_gram21_right := by decide +kernel

private def box27823_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram21_left.bind (run row27823Orientation.signs 32 0xb1626132b23161b021306320321063b932b992b69683b261b2319231b03161b021306320321063b932b961a892b681939683b152915260b1b051b2319231b031502161b021306320321063b961a8a19498b391b381b3b1529152605232b150b1b251b051b231b03121303210))).map Grid.toRows)
private def box27823_1_gram22_run0 : Option (Grid 12) := box27823_1_gram22_run0Rows.map Grid.ofRows
private theorem box27823_1_gram22_run0_eq : (box27823_1_gram21_left.bind (run row27823Orientation.signs 32 0xb1626132b23161b021306320321063b932b992b69683b261b2319231b03161b021306320321063b932b961a892b681939683b152915260b1b051b2319231b031502161b021306320321063b961a8a19498b391b381b3b1529152605232b150b1b251b051b231b03121303210)) = box27823_1_gram22_run0 := by decide +kernel

private def box27823_1_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram22_run0.bind (run row27823Orientation.signs 22 0xb1626132b23161b021306320321063b932b992b69683b261b2319231b03161b021306320321063b932b961a8))).map Grid.toRows)
private def box27823_1_gram22_run32 : Option (Grid 12) := box27823_1_gram22_run32Rows.map Grid.ofRows
private theorem box27823_1_gram22_run32_eq : (box27823_1_gram22_run0.bind (run row27823Orientation.signs 22 0xb1626132b23161b021306320321063b932b992b69683b261b2319231b03161b021306320321063b932b961a8)) = box27823_1_gram22_run32 := by decide +kernel

private theorem box27823_1_gram22_run : box27823_1_gram21_left.bind (run row27823Orientation.signs 54 0xb1626132b23161b021306320321063b932b992b69683b261b2319231b03161b021306320321063b932b961a892b681939683b152915260b1b051b2319231b031502161b021306320321063b961a8a19498b391b381b3b1529152605232b150b1b251b051b231b03121303210) = box27823_1_gram22_run32 :=
  run_from_eq row27823Orientation.signs 32 22 0xb1626132b23161b021306320321063b932b992b69683b261b2319231b03161b021306320321063b932b961a892b681939683b152915260b1b051b2319231b031502161b021306320321063b961a8a19498b391b381b3b1529152605232b150b1b251b051b231b03121303210 box27823_1_gram22_run0_eq (box27823_1_gram22_run32_eq)

def box27823_1_gram22 : Tree 12 := .close 54 0xb1626132b23161b021306320321063b932b992b69683b261b2319231b03161b021306320321063b932b961a892b681939683b152915260b1b051b2319231b031502161b021306320321063b961a8a19498b391b381b3b1529152605232b150b1b251b051b231b03121303210
private theorem box27823_1_gram22_checked : box27823_1_gram22.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box27823_1_gram22_run (by decide +kernel)

private def box27823_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram21_right.bind (run row27823Orientation.signs 10 0x312032b992b692b3965365b252b132b1b2315310))).map Grid.toRows)
private def box27823_1_gram23_run0 : Option (Grid 12) := box27823_1_gram23_run0Rows.map Grid.ofRows
private theorem box27823_1_gram23_run0_eq : (box27823_1_gram21_right.bind (run row27823Orientation.signs 10 0x312032b992b692b3965365b252b132b1b2315310)) = box27823_1_gram23_run0 := by decide +kernel

private theorem box27823_1_gram23_run : box27823_1_gram21_right.bind (run row27823Orientation.signs 10 0x312032b992b692b3965365b252b132b1b2315310) = box27823_1_gram23_run0 :=
  box27823_1_gram23_run0_eq

def box27823_1_gram23 : Tree 12 := .close 10 0x312032b992b692b3965365b252b132b1b2315310
private theorem box27823_1_gram23_checked : box27823_1_gram23.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box27823_1_gram23_run (by decide +kernel)

def box27823_1_gram21 : Tree 12 := .split 43 0x9683925332b1b251502121306320321063b9b152605232b150b1b251b231b0312130321021303210b15232b1b251b2312130321032b1b2512130321032b1b25121303210b15232b1b25121b0b21091b8b251b051b031 3 11 (-79841950756729) box27823_1_gram22 box27823_1_gram23
private theorem box27823_1_gram21_checked : box27823_1_gram21.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box27823_1_gram21_run box27823_1_gram21_left_eq box27823_1_gram21_right_eq box27823_1_gram22_checked box27823_1_gram23_checked

private def box27823_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram20_right.bind (run row27823Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27823_1_gram24_run0 : Option (Grid 12) := box27823_1_gram24_run0Rows.map Grid.ofRows
private theorem box27823_1_gram24_run0_eq : (box27823_1_gram20_right.bind (run row27823Orientation.signs 1 0xb041)) = box27823_1_gram24_run0 := by decide +kernel

private theorem box27823_1_gram24_run : box27823_1_gram20_right.bind (run row27823Orientation.signs 1 0xb041) = box27823_1_gram24_run0 :=
  box27823_1_gram24_run0_eq

private def box27823_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram24_run0 0 0 3 11 (-79841950756729) false).map Grid.toRows)
private def box27823_1_gram24_left : Option (Grid 12) := box27823_1_gram24_leftRows.map Grid.ofRows
private theorem box27823_1_gram24_left_eq : splitChild? row27823Orientation.signs box27823_1_gram24_run0 0 0 3 11 (-79841950756729) false = box27823_1_gram24_left := by decide +kernel

private def box27823_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram24_run0 0 0 3 11 (-79841950756729) true).map Grid.toRows)
private def box27823_1_gram24_right : Option (Grid 12) := box27823_1_gram24_rightRows.map Grid.ofRows
private theorem box27823_1_gram24_right_eq : splitChild? row27823Orientation.signs box27823_1_gram24_run0 0 0 3 11 (-79841950756729) true = box27823_1_gram24_right := by decide +kernel

private def box27823_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram24_left.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_1_gram25_run0 : Option (Grid 12) := box27823_1_gram25_run0Rows.map Grid.ofRows
private theorem box27823_1_gram25_run0_eq : (box27823_1_gram24_left.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_1_gram25_run0 := by decide +kernel

private theorem box27823_1_gram25_run : box27823_1_gram24_left.bind (run row27823Orientation.signs 1 0x98b3) = box27823_1_gram25_run0 :=
  box27823_1_gram25_run0_eq

private def box27823_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram25_run0 0 0 1 11 (82882395905780) false).map Grid.toRows)
private def box27823_1_gram25_left : Option (Grid 12) := box27823_1_gram25_leftRows.map Grid.ofRows
private theorem box27823_1_gram25_left_eq : splitChild? row27823Orientation.signs box27823_1_gram25_run0 0 0 1 11 (82882395905780) false = box27823_1_gram25_left := by decide +kernel

private def box27823_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram25_run0 0 0 1 11 (82882395905780) true).map Grid.toRows)
private def box27823_1_gram25_right : Option (Grid 12) := box27823_1_gram25_rightRows.map Grid.ofRows
private theorem box27823_1_gram25_right_eq : splitChild? row27823Orientation.signs box27823_1_gram25_run0 0 0 1 11 (82882395905780) true = box27823_1_gram25_right := by decide +kernel

private def box27823_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram25_left.bind (run row27823Orientation.signs 3 0x91b8849384b1))).map Grid.toRows)
private def box27823_1_gram26_run0 : Option (Grid 12) := box27823_1_gram26_run0Rows.map Grid.ofRows
private theorem box27823_1_gram26_run0_eq : (box27823_1_gram25_left.bind (run row27823Orientation.signs 3 0x91b8849384b1)) = box27823_1_gram26_run0 := by decide +kernel

private theorem box27823_1_gram26_run : box27823_1_gram25_left.bind (run row27823Orientation.signs 3 0x91b8849384b1) = box27823_1_gram26_run0 :=
  box27823_1_gram26_run0_eq

private def box27823_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram26_run0 0 0 3 11 (-90702153511244) false).map Grid.toRows)
private def box27823_1_gram26_left : Option (Grid 12) := box27823_1_gram26_leftRows.map Grid.ofRows
private theorem box27823_1_gram26_left_eq : splitChild? row27823Orientation.signs box27823_1_gram26_run0 0 0 3 11 (-90702153511244) false = box27823_1_gram26_left := by decide +kernel

private def box27823_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram26_run0 0 0 3 11 (-90702153511244) true).map Grid.toRows)
private def box27823_1_gram26_right : Option (Grid 12) := box27823_1_gram26_rightRows.map Grid.ofRows
private theorem box27823_1_gram26_right_eq : splitChild? row27823Orientation.signs box27823_1_gram26_run0 0 0 3 11 (-90702153511244) true = box27823_1_gram26_right := by decide +kernel

private def box27823_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram26_left.bind (run row27823Orientation.signs 17 0xa094a062a981a2816081826161a8a184819361b021b0849098b391b380b380b1b031))).map Grid.toRows)
private def box27823_1_gram27_run0 : Option (Grid 12) := box27823_1_gram27_run0Rows.map Grid.ofRows
private theorem box27823_1_gram27_run0_eq : (box27823_1_gram26_left.bind (run row27823Orientation.signs 17 0xa094a062a981a2816081826161a8a184819361b021b0849098b391b380b380b1b031)) = box27823_1_gram27_run0 := by decide +kernel

private theorem box27823_1_gram27_run : box27823_1_gram26_left.bind (run row27823Orientation.signs 17 0xa094a062a981a2816081826161a8a184819361b021b0849098b391b380b380b1b031) = box27823_1_gram27_run0 :=
  box27823_1_gram27_run0_eq

def box27823_1_gram27 : Tree 12 := .close 17 0xa094a062a981a2816081826161a8a184819361b021b0849098b391b380b380b1b031
private theorem box27823_1_gram27_checked : box27823_1_gram27.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box27823_1_gram27_run (by decide +kernel)

private def box27823_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram26_right.bind (run row27823Orientation.signs 17 0xb2a1ba61b26161a8a186a1848193ba8161b021b08490b21098b391b380b3b253b031))).map Grid.toRows)
private def box27823_1_gram28_run0 : Option (Grid 12) := box27823_1_gram28_run0Rows.map Grid.ofRows
private theorem box27823_1_gram28_run0_eq : (box27823_1_gram26_right.bind (run row27823Orientation.signs 17 0xb2a1ba61b26161a8a186a1848193ba8161b021b08490b21098b391b380b3b253b031)) = box27823_1_gram28_run0 := by decide +kernel

private theorem box27823_1_gram28_run : box27823_1_gram26_right.bind (run row27823Orientation.signs 17 0xb2a1ba61b26161a8a186a1848193ba8161b021b08490b21098b391b380b3b253b031) = box27823_1_gram28_run0 :=
  box27823_1_gram28_run0_eq

def box27823_1_gram28 : Tree 12 := .close 17 0xb2a1ba61b26161a8a186a1848193ba8161b021b08490b21098b391b380b3b253b031
private theorem box27823_1_gram28_checked : box27823_1_gram28.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box27823_1_gram28_run (by decide +kernel)

def box27823_1_gram26 : Tree 12 := .split 3 0x91b8849384b1 3 11 (-90702153511244) box27823_1_gram27 box27823_1_gram28
private theorem box27823_1_gram26_checked : box27823_1_gram26.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram25_left = true :=
  Tree.checkToFrom_split_eq box27823_1_gram26_run box27823_1_gram26_left_eq box27823_1_gram26_right_eq box27823_1_gram27_checked box27823_1_gram28_checked

private def box27823_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram25_right.bind (run row27823Orientation.signs 7 0xa186618464a8849384b143b1b041))).map Grid.toRows)
private def box27823_1_gram29_run0 : Option (Grid 12) := box27823_1_gram29_run0Rows.map Grid.ofRows
private theorem box27823_1_gram29_run0_eq : (box27823_1_gram25_right.bind (run row27823Orientation.signs 7 0xa186618464a8849384b143b1b041)) = box27823_1_gram29_run0 := by decide +kernel

private theorem box27823_1_gram29_run : box27823_1_gram25_right.bind (run row27823Orientation.signs 7 0xa186618464a8849384b143b1b041) = box27823_1_gram29_run0 :=
  box27823_1_gram29_run0_eq

private def box27823_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram29_run0 0 0 3 11 (-90702153511244) false).map Grid.toRows)
private def box27823_1_gram29_left : Option (Grid 12) := box27823_1_gram29_leftRows.map Grid.ofRows
private theorem box27823_1_gram29_left_eq : splitChild? row27823Orientation.signs box27823_1_gram29_run0 0 0 3 11 (-90702153511244) false = box27823_1_gram29_left := by decide +kernel

private def box27823_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram29_run0 0 0 3 11 (-90702153511244) true).map Grid.toRows)
private def box27823_1_gram29_right : Option (Grid 12) := box27823_1_gram29_rightRows.map Grid.ofRows
private theorem box27823_1_gram29_right_eq : splitChild? row27823Orientation.signs box27823_1_gram29_run0 0 0 3 11 (-90702153511244) true = box27823_1_gram29_right := by decide +kernel

private def box27823_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram29_left.bind (run row27823Orientation.signs 25 0xa09440939083a062439180914091913060b490a4a094a062a981a281215064a860b4a18498b391b3b493849343b150b1b031))).map Grid.toRows)
private def box27823_1_gram30_run0 : Option (Grid 12) := box27823_1_gram30_run0Rows.map Grid.ofRows
private theorem box27823_1_gram30_run0_eq : (box27823_1_gram29_left.bind (run row27823Orientation.signs 25 0xa09440939083a062439180914091913060b490a4a094a062a981a281215064a860b4a18498b391b3b493849343b150b1b031)) = box27823_1_gram30_run0 := by decide +kernel

private theorem box27823_1_gram30_run : box27823_1_gram29_left.bind (run row27823Orientation.signs 25 0xa09440939083a062439180914091913060b490a4a094a062a981a281215064a860b4a18498b391b3b493849343b150b1b031) = box27823_1_gram30_run0 :=
  box27823_1_gram30_run0_eq

def box27823_1_gram30 : Tree 12 := .close 25 0xa09440939083a062439180914091913060b490a4a094a062a981a281215064a860b4a18498b391b3b493849343b150b1b031
private theorem box27823_1_gram30_checked : box27823_1_gram30.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram29_left = true :=
  Tree.checkToFrom_close_eq box27823_1_gram30_run (by decide +kernel)

private def box27823_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram29_right.bind (run row27823Orientation.signs 15 0xa0949053a06260b1a981a28161b021b0a18491b381b3b25353b150b1b031))).map Grid.toRows)
private def box27823_1_gram31_run0 : Option (Grid 12) := box27823_1_gram31_run0Rows.map Grid.ofRows
private theorem box27823_1_gram31_run0_eq : (box27823_1_gram29_right.bind (run row27823Orientation.signs 15 0xa0949053a06260b1a981a28161b021b0a18491b381b3b25353b150b1b031)) = box27823_1_gram31_run0 := by decide +kernel

private theorem box27823_1_gram31_run : box27823_1_gram29_right.bind (run row27823Orientation.signs 15 0xa0949053a06260b1a981a28161b021b0a18491b381b3b25353b150b1b031) = box27823_1_gram31_run0 :=
  box27823_1_gram31_run0_eq

def box27823_1_gram31 : Tree 12 := .close 15 0xa0949053a06260b1a981a28161b021b0a18491b381b3b25353b150b1b031
private theorem box27823_1_gram31_checked : box27823_1_gram31.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box27823_1_gram31_run (by decide +kernel)

def box27823_1_gram29 : Tree 12 := .split 7 0xa186618464a8849384b143b1b041 3 11 (-90702153511244) box27823_1_gram30 box27823_1_gram31
private theorem box27823_1_gram29_checked : box27823_1_gram29.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram25_right = true :=
  Tree.checkToFrom_split_eq box27823_1_gram29_run box27823_1_gram29_left_eq box27823_1_gram29_right_eq box27823_1_gram30_checked box27823_1_gram31_checked

def box27823_1_gram25 : Tree 12 := .split 1 0x98b3 1 11 (82882395905780) box27823_1_gram26 box27823_1_gram29
private theorem box27823_1_gram25_checked : box27823_1_gram25.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box27823_1_gram25_run box27823_1_gram25_left_eq box27823_1_gram25_right_eq box27823_1_gram26_checked box27823_1_gram29_checked

private theorem box27823_1_gram32_run : box27823_1_gram24_right.bind (run row27823Orientation.signs 0 0x0) = box27823_1_gram24_right :=
  run_from_zero row27823Orientation.signs 0 box27823_1_gram24_right

private def box27823_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram24_right 0 0 1 11 (82882395905780) false).map Grid.toRows)
private def box27823_1_gram32_left : Option (Grid 12) := box27823_1_gram32_leftRows.map Grid.ofRows
private theorem box27823_1_gram32_left_eq : splitChild? row27823Orientation.signs box27823_1_gram24_right 0 0 1 11 (82882395905780) false = box27823_1_gram32_left := by decide +kernel

private def box27823_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram24_right 0 0 1 11 (82882395905780) true).map Grid.toRows)
private def box27823_1_gram32_right : Option (Grid 12) := box27823_1_gram32_rightRows.map Grid.ofRows
private theorem box27823_1_gram32_right_eq : splitChild? row27823Orientation.signs box27823_1_gram24_right 0 0 1 11 (82882395905780) true = box27823_1_gram32_right := by decide +kernel

private def box27823_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram32_left.bind (run row27823Orientation.signs 7 0x321061b82150b210849350b1b031))).map Grid.toRows)
private def box27823_1_gram33_run0 : Option (Grid 12) := box27823_1_gram33_run0Rows.map Grid.ofRows
private theorem box27823_1_gram33_run0_eq : (box27823_1_gram32_left.bind (run row27823Orientation.signs 7 0x321061b82150b210849350b1b031)) = box27823_1_gram33_run0 := by decide +kernel

private theorem box27823_1_gram33_run : box27823_1_gram32_left.bind (run row27823Orientation.signs 7 0x321061b82150b210849350b1b031) = box27823_1_gram33_run0 :=
  box27823_1_gram33_run0_eq

private def box27823_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram33_run0 0 0 3 11 (-68981748002214) false).map Grid.toRows)
private def box27823_1_gram33_left : Option (Grid 12) := box27823_1_gram33_leftRows.map Grid.ofRows
private theorem box27823_1_gram33_left_eq : splitChild? row27823Orientation.signs box27823_1_gram33_run0 0 0 3 11 (-68981748002214) false = box27823_1_gram33_left := by decide +kernel

private def box27823_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram33_run0 0 0 3 11 (-68981748002214) true).map Grid.toRows)
private def box27823_1_gram33_right : Option (Grid 12) := box27823_1_gram33_rightRows.map Grid.ofRows
private theorem box27823_1_gram33_right_eq : splitChild? row27823Orientation.signs box27823_1_gram33_run0 0 0 3 11 (-68981748002214) true = box27823_1_gram33_right := by decide +kernel

private def box27823_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram33_left.bind (run row27823Orientation.signs 28 0xa82182302130321032b921a892b6a1848193925382b19681a281b261826161b021b0849061a8a19498b382b391b381b380b3b25353b1b031))).map Grid.toRows)
private def box27823_1_gram34_run0 : Option (Grid 12) := box27823_1_gram34_run0Rows.map Grid.ofRows
private theorem box27823_1_gram34_run0_eq : (box27823_1_gram33_left.bind (run row27823Orientation.signs 28 0xa82182302130321032b921a892b6a1848193925382b19681a281b261826161b021b0849061a8a19498b382b391b381b380b3b25353b1b031)) = box27823_1_gram34_run0 := by decide +kernel

private theorem box27823_1_gram34_run : box27823_1_gram33_left.bind (run row27823Orientation.signs 28 0xa82182302130321032b921a892b6a1848193925382b19681a281b261826161b021b0849061a8a19498b382b391b381b380b3b25353b1b031) = box27823_1_gram34_run0 :=
  box27823_1_gram34_run0_eq

def box27823_1_gram34 : Tree 12 := .close 28 0xa82182302130321032b921a892b6a1848193925382b19681a281b261826161b021b0849061a8a19498b382b391b381b380b3b25353b1b031
private theorem box27823_1_gram34_checked : box27823_1_gram34.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram33_left = true :=
  Tree.checkToFrom_close_eq box27823_1_gram34_run (by decide +kernel)

private def box27823_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram33_right.bind (run row27823Orientation.signs 18 0x321021a8a18482b332b1a281b261826161b021b08490b21098b381b380b3b25353b1b031))).map Grid.toRows)
private def box27823_1_gram35_run0 : Option (Grid 12) := box27823_1_gram35_run0Rows.map Grid.ofRows
private theorem box27823_1_gram35_run0_eq : (box27823_1_gram33_right.bind (run row27823Orientation.signs 18 0x321021a8a18482b332b1a281b261826161b021b08490b21098b381b380b3b25353b1b031)) = box27823_1_gram35_run0 := by decide +kernel

private theorem box27823_1_gram35_run : box27823_1_gram33_right.bind (run row27823Orientation.signs 18 0x321021a8a18482b332b1a281b261826161b021b08490b21098b381b380b3b25353b1b031) = box27823_1_gram35_run0 :=
  box27823_1_gram35_run0_eq

def box27823_1_gram35 : Tree 12 := .close 18 0x321021a8a18482b332b1a281b261826161b021b08490b21098b381b380b3b25353b1b031
private theorem box27823_1_gram35_checked : box27823_1_gram35.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box27823_1_gram35_run (by decide +kernel)

def box27823_1_gram33 : Tree 12 := .split 7 0x321061b82150b210849350b1b031 3 11 (-68981748002214) box27823_1_gram34 box27823_1_gram35
private theorem box27823_1_gram33_checked : box27823_1_gram33.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram32_left = true :=
  Tree.checkToFrom_split_eq box27823_1_gram33_run box27823_1_gram33_left_eq box27823_1_gram33_right_eq box27823_1_gram34_checked box27823_1_gram35_checked

private theorem box27823_1_gram36_run : box27823_1_gram32_right.bind (run row27823Orientation.signs 0 0x0) = box27823_1_gram32_right :=
  run_from_zero row27823Orientation.signs 0 box27823_1_gram32_right

private def box27823_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram32_right 0 0 3 11 (-68981748002214) false).map Grid.toRows)
private def box27823_1_gram36_left : Option (Grid 12) := box27823_1_gram36_leftRows.map Grid.ofRows
private theorem box27823_1_gram36_left_eq : splitChild? row27823Orientation.signs box27823_1_gram32_right 0 0 3 11 (-68981748002214) false = box27823_1_gram36_left := by decide +kernel

private def box27823_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram32_right 0 0 3 11 (-68981748002214) true).map Grid.toRows)
private def box27823_1_gram36_right : Option (Grid 12) := box27823_1_gram36_rightRows.map Grid.ofRows
private theorem box27823_1_gram36_right_eq : splitChild? row27823Orientation.signs box27823_1_gram32_right 0 0 3 11 (-68981748002214) true = box27823_1_gram36_right := by decide +kernel

private def box27823_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram36_left.bind (run row27823Orientation.signs 19 0xa094a06260b1a981a281a18461a8a194a981903161b021b098b391b381b38493b25343b1b031))).map Grid.toRows)
private def box27823_1_gram37_run0 : Option (Grid 12) := box27823_1_gram37_run0Rows.map Grid.ofRows
private theorem box27823_1_gram37_run0_eq : (box27823_1_gram36_left.bind (run row27823Orientation.signs 19 0xa094a06260b1a981a281a18461a8a194a981903161b021b098b391b381b38493b25343b1b031)) = box27823_1_gram37_run0 := by decide +kernel

private theorem box27823_1_gram37_run : box27823_1_gram36_left.bind (run row27823Orientation.signs 19 0xa094a06260b1a981a281a18461a8a194a981903161b021b098b391b381b38493b25343b1b031) = box27823_1_gram37_run0 :=
  box27823_1_gram37_run0_eq

def box27823_1_gram37 : Tree 12 := .close 19 0xa094a06260b1a981a281a18461a8a194a981903161b021b098b391b381b38493b25343b1b031
private theorem box27823_1_gram37_checked : box27823_1_gram37.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram36_left = true :=
  Tree.checkToFrom_close_eq box27823_1_gram37_run (by decide +kernel)

private def box27823_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram36_right.bind (run row27823Orientation.signs 20 0xa06260b1a281a0818261a04161a8a1848193809161b021b0849098b382b391b380b3b25353b1b031))).map Grid.toRows)
private def box27823_1_gram38_run0 : Option (Grid 12) := box27823_1_gram38_run0Rows.map Grid.ofRows
private theorem box27823_1_gram38_run0_eq : (box27823_1_gram36_right.bind (run row27823Orientation.signs 20 0xa06260b1a281a0818261a04161a8a1848193809161b021b0849098b382b391b380b3b25353b1b031)) = box27823_1_gram38_run0 := by decide +kernel

private theorem box27823_1_gram38_run : box27823_1_gram36_right.bind (run row27823Orientation.signs 20 0xa06260b1a281a0818261a04161a8a1848193809161b021b0849098b382b391b380b3b25353b1b031) = box27823_1_gram38_run0 :=
  box27823_1_gram38_run0_eq

def box27823_1_gram38 : Tree 12 := .close 20 0xa06260b1a281a0818261a04161a8a1848193809161b021b0849098b382b391b380b3b25353b1b031
private theorem box27823_1_gram38_checked : box27823_1_gram38.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram36_right = true :=
  Tree.checkToFrom_close_eq box27823_1_gram38_run (by decide +kernel)

def box27823_1_gram36 : Tree 12 := .split 0 0x0 3 11 (-68981748002214) box27823_1_gram37 box27823_1_gram38
private theorem box27823_1_gram36_checked : box27823_1_gram36.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram32_right = true :=
  Tree.checkToFrom_split_eq box27823_1_gram36_run box27823_1_gram36_left_eq box27823_1_gram36_right_eq box27823_1_gram37_checked box27823_1_gram38_checked

def box27823_1_gram32 : Tree 12 := .split 0 0x0 1 11 (82882395905780) box27823_1_gram33 box27823_1_gram36
private theorem box27823_1_gram32_checked : box27823_1_gram32.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram24_right = true :=
  Tree.checkToFrom_split_eq box27823_1_gram32_run box27823_1_gram32_left_eq box27823_1_gram32_right_eq box27823_1_gram33_checked box27823_1_gram36_checked

def box27823_1_gram24 : Tree 12 := .split 1 0xb041 3 11 (-79841950756729) box27823_1_gram25 box27823_1_gram32
private theorem box27823_1_gram24_checked : box27823_1_gram24.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box27823_1_gram24_run box27823_1_gram24_left_eq box27823_1_gram24_right_eq box27823_1_gram25_checked box27823_1_gram32_checked

def box27823_1_gram20 : Tree 12 := .split 1 0x98b3 1 11 (61672151111701) box27823_1_gram21 box27823_1_gram24
private theorem box27823_1_gram20_checked : box27823_1_gram20.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box27823_1_gram20_run box27823_1_gram20_left_eq box27823_1_gram20_right_eq box27823_1_gram21_checked box27823_1_gram24_checked

private def box27823_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram19_right.bind (run row27823Orientation.signs 2 0x93b898b3))).map Grid.toRows)
private def box27823_1_gram39_run0 : Option (Grid 12) := box27823_1_gram39_run0Rows.map Grid.ofRows
private theorem box27823_1_gram39_run0_eq : (box27823_1_gram19_right.bind (run row27823Orientation.signs 2 0x93b898b3)) = box27823_1_gram39_run0 := by decide +kernel

private theorem box27823_1_gram39_run : box27823_1_gram19_right.bind (run row27823Orientation.signs 2 0x93b898b3) = box27823_1_gram39_run0 :=
  box27823_1_gram39_run0_eq

def box27823_1_gram39 : Tree 12 := .close 2 0x93b898b3
private theorem box27823_1_gram39_checked : box27823_1_gram39.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box27823_1_gram39_run (by decide +kernel)

def box27823_1_gram19 : Tree 12 := .split 0 0x0 3 11 (-58121545247699) box27823_1_gram20 box27823_1_gram39
private theorem box27823_1_gram19_checked : box27823_1_gram19.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box27823_1_gram19_run box27823_1_gram19_left_eq box27823_1_gram19_right_eq box27823_1_gram20_checked box27823_1_gram39_checked

private def box27823_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram18_right.bind (run row27823Orientation.signs 3 0x71b5b781b041))).map Grid.toRows)
private def box27823_1_gram40_run0 : Option (Grid 12) := box27823_1_gram40_run0Rows.map Grid.ofRows
private theorem box27823_1_gram40_run0_eq : (box27823_1_gram18_right.bind (run row27823Orientation.signs 3 0x71b5b781b041)) = box27823_1_gram40_run0 := by decide +kernel

private theorem box27823_1_gram40_run : box27823_1_gram18_right.bind (run row27823Orientation.signs 3 0x71b5b781b041) = box27823_1_gram40_run0 :=
  box27823_1_gram40_run0_eq

private def box27823_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram40_run0 0 0 3 11 (-58121545247699) false).map Grid.toRows)
private def box27823_1_gram40_left : Option (Grid 12) := box27823_1_gram40_leftRows.map Grid.ofRows
private theorem box27823_1_gram40_left_eq : splitChild? row27823Orientation.signs box27823_1_gram40_run0 0 0 3 11 (-58121545247699) false = box27823_1_gram40_left := by decide +kernel

private def box27823_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram40_run0 0 0 3 11 (-58121545247699) true).map Grid.toRows)
private def box27823_1_gram40_right : Option (Grid 12) := box27823_1_gram40_rightRows.map Grid.ofRows
private theorem box27823_1_gram40_right_eq : splitChild? row27823Orientation.signs box27823_1_gram40_run0 0 0 3 11 (-58121545247699) true = box27823_1_gram40_right := by decide +kernel

private def box27823_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram40_left.bind (run row27823Orientation.signs 13 0xa186618464a8849384b143b1b184b481849384b198b3b25343b1))).map Grid.toRows)
private def box27823_1_gram41_run0 : Option (Grid 12) := box27823_1_gram41_run0Rows.map Grid.ofRows
private theorem box27823_1_gram41_run0_eq : (box27823_1_gram40_left.bind (run row27823Orientation.signs 13 0xa186618464a8849384b143b1b184b481849384b198b3b25343b1)) = box27823_1_gram41_run0 := by decide +kernel

private theorem box27823_1_gram41_run : box27823_1_gram40_left.bind (run row27823Orientation.signs 13 0xa186618464a8849384b143b1b184b481849384b198b3b25343b1) = box27823_1_gram41_run0 :=
  box27823_1_gram41_run0_eq

private def box27823_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram41_run0 0 0 1 11 (144908086424633) false).map Grid.toRows)
private def box27823_1_gram41_left : Option (Grid 12) := box27823_1_gram41_leftRows.map Grid.ofRows
private theorem box27823_1_gram41_left_eq : splitChild? row27823Orientation.signs box27823_1_gram41_run0 0 0 1 11 (144908086424633) false = box27823_1_gram41_left := by decide +kernel

private def box27823_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram41_run0 0 0 1 11 (144908086424633) true).map Grid.toRows)
private def box27823_1_gram41_right : Option (Grid 12) := box27823_1_gram41_rightRows.map Grid.ofRows
private theorem box27823_1_gram41_right_eq : splitChild? row27823Orientation.signs box27823_1_gram41_run0 0 0 1 11 (144908086424633) true = box27823_1_gram41_right := by decide +kernel

private def box27823_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram41_left.bind (run row27823Orientation.signs 14 0xa2818271321021a7a281a041215061a8a184849384b143b150b1b031))).map Grid.toRows)
private def box27823_1_gram42_run0 : Option (Grid 12) := box27823_1_gram42_run0Rows.map Grid.ofRows
private theorem box27823_1_gram42_run0_eq : (box27823_1_gram41_left.bind (run row27823Orientation.signs 14 0xa2818271321021a7a281a041215061a8a184849384b143b150b1b031)) = box27823_1_gram42_run0 := by decide +kernel

private theorem box27823_1_gram42_run : box27823_1_gram41_left.bind (run row27823Orientation.signs 14 0xa2818271321021a7a281a041215061a8a184849384b143b150b1b031) = box27823_1_gram42_run0 :=
  box27823_1_gram42_run0_eq

private def box27823_1_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram42_run0 0 0 3 11 (-79841950756729) false).map Grid.toRows)
private def box27823_1_gram42_left : Option (Grid 12) := box27823_1_gram42_leftRows.map Grid.ofRows
private theorem box27823_1_gram42_left_eq : splitChild? row27823Orientation.signs box27823_1_gram42_run0 0 0 3 11 (-79841950756729) false = box27823_1_gram42_left := by decide +kernel

private def box27823_1_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram42_run0 0 0 3 11 (-79841950756729) true).map Grid.toRows)
private def box27823_1_gram42_right : Option (Grid 12) := box27823_1_gram42_rightRows.map Grid.ofRows
private theorem box27823_1_gram42_right_eq : splitChild? row27823Orientation.signs box27823_1_gram42_run0 0 0 3 11 (-79841950756729) true = box27823_1_gram42_right := by decide +kernel

private def box27823_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram42_left.bind (run row27823Orientation.signs 17 0x913090a4a062a981a28140312130321021a760b4a18498b391b3b493849343b1b031))).map Grid.toRows)
private def box27823_1_gram43_run0 : Option (Grid 12) := box27823_1_gram43_run0Rows.map Grid.ofRows
private theorem box27823_1_gram43_run0_eq : (box27823_1_gram42_left.bind (run row27823Orientation.signs 17 0x913090a4a062a981a28140312130321021a760b4a18498b391b3b493849343b1b031)) = box27823_1_gram43_run0 := by decide +kernel

private theorem box27823_1_gram43_run : box27823_1_gram42_left.bind (run row27823Orientation.signs 17 0x913090a4a062a981a28140312130321021a760b4a18498b391b3b493849343b1b031) = box27823_1_gram43_run0 :=
  box27823_1_gram43_run0_eq

def box27823_1_gram43 : Tree 12 := .close 17 0x913090a4a062a981a28140312130321021a760b4a18498b391b3b493849343b1b031
private theorem box27823_1_gram43_checked : box27823_1_gram43.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram42_left = true :=
  Tree.checkToFrom_close_eq box27823_1_gram43_run (by decide +kernel)

private def box27823_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram42_right.bind (run row27823Orientation.signs 7 0xa394a0948091a98163b898b391b3))).map Grid.toRows)
private def box27823_1_gram44_run0 : Option (Grid 12) := box27823_1_gram44_run0Rows.map Grid.ofRows
private theorem box27823_1_gram44_run0_eq : (box27823_1_gram42_right.bind (run row27823Orientation.signs 7 0xa394a0948091a98163b898b391b3)) = box27823_1_gram44_run0 := by decide +kernel

private theorem box27823_1_gram44_run : box27823_1_gram42_right.bind (run row27823Orientation.signs 7 0xa394a0948091a98163b898b391b3) = box27823_1_gram44_run0 :=
  box27823_1_gram44_run0_eq

private def box27823_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram44_run0 0 0 1 11 (124500363562246) false).map Grid.toRows)
private def box27823_1_gram44_left : Option (Grid 12) := box27823_1_gram44_leftRows.map Grid.ofRows
private theorem box27823_1_gram44_left_eq : splitChild? row27823Orientation.signs box27823_1_gram44_run0 0 0 1 11 (124500363562246) false = box27823_1_gram44_left := by decide +kernel

private def box27823_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_1_gram44_run0 0 0 1 11 (124500363562246) true).map Grid.toRows)
private def box27823_1_gram44_right : Option (Grid 12) := box27823_1_gram44_rightRows.map Grid.ofRows
private theorem box27823_1_gram44_right_eq : splitChild? row27823Orientation.signs box27823_1_gram44_run0 0 0 1 11 (124500363562246) true = box27823_1_gram44_right := by decide +kernel

private def box27823_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram44_left.bind (run row27823Orientation.signs 32 0x21b661b5b25365325341213054206320321021a742b6b253a28142312130321021a782b3b253a281827142512130321021a782b3a281827154903250215021a7a184849384b154b143b150b1b481b031))).map Grid.toRows)
private def box27823_1_gram45_run0 : Option (Grid 12) := box27823_1_gram45_run0Rows.map Grid.ofRows
private theorem box27823_1_gram45_run0_eq : (box27823_1_gram44_left.bind (run row27823Orientation.signs 32 0x21b661b5b25365325341213054206320321021a742b6b253a28142312130321021a782b3b253a281827142512130321021a782b3a281827154903250215021a7a184849384b154b143b150b1b481b031)) = box27823_1_gram45_run0 := by decide +kernel

private def box27823_1_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram45_run0.bind (run row27823Orientation.signs 8 0x21b661b5b25365325341213054206320))).map Grid.toRows)
private def box27823_1_gram45_run32 : Option (Grid 12) := box27823_1_gram45_run32Rows.map Grid.ofRows
private theorem box27823_1_gram45_run32_eq : (box27823_1_gram45_run0.bind (run row27823Orientation.signs 8 0x21b661b5b25365325341213054206320)) = box27823_1_gram45_run32 := by decide +kernel

private theorem box27823_1_gram45_run : box27823_1_gram44_left.bind (run row27823Orientation.signs 40 0x21b661b5b25365325341213054206320321021a742b6b253a28142312130321021a782b3b253a281827142512130321021a782b3a281827154903250215021a7a184849384b154b143b150b1b481b031) = box27823_1_gram45_run32 :=
  run_from_eq row27823Orientation.signs 32 8 0x21b661b5b25365325341213054206320321021a742b6b253a28142312130321021a782b3b253a281827142512130321021a782b3a281827154903250215021a7a184849384b154b143b150b1b481b031 box27823_1_gram45_run0_eq (box27823_1_gram45_run32_eq)

def box27823_1_gram45 : Tree 12 := .close 40 0x21b661b5b25365325341213054206320321021a742b6b253a28142312130321021a782b3b253a281827142512130321021a782b3a281827154903250215021a7a184849384b154b143b150b1b481b031
private theorem box27823_1_gram45_checked : box27823_1_gram45.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram44_left = true :=
  Tree.checkToFrom_close_eq box27823_1_gram45_run (by decide +kernel)

private def box27823_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram44_right.bind (run row27823Orientation.signs 24 0xa06260b1a271a2b0a280823021306120321021a771b5a18480b38493a253a06284b1a3b143b160b1ba81b781b041b031))).map Grid.toRows)
private def box27823_1_gram46_run0 : Option (Grid 12) := box27823_1_gram46_run0Rows.map Grid.ofRows
private theorem box27823_1_gram46_run0_eq : (box27823_1_gram44_right.bind (run row27823Orientation.signs 24 0xa06260b1a271a2b0a280823021306120321021a771b5a18480b38493a253a06284b1a3b143b160b1ba81b781b041b031)) = box27823_1_gram46_run0 := by decide +kernel

private theorem box27823_1_gram46_run : box27823_1_gram44_right.bind (run row27823Orientation.signs 24 0xa06260b1a271a2b0a280823021306120321021a771b5a18480b38493a253a06284b1a3b143b160b1ba81b781b041b031) = box27823_1_gram46_run0 :=
  box27823_1_gram46_run0_eq

def box27823_1_gram46 : Tree 12 := .close 24 0xa06260b1a271a2b0a280823021306120321021a771b5a18480b38493a253a06284b1a3b143b160b1ba81b781b041b031
private theorem box27823_1_gram46_checked : box27823_1_gram46.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram44_right = true :=
  Tree.checkToFrom_close_eq box27823_1_gram46_run (by decide +kernel)

def box27823_1_gram44 : Tree 12 := .split 7 0xa394a0948091a98163b898b391b3 1 11 (124500363562246) box27823_1_gram45 box27823_1_gram46
private theorem box27823_1_gram44_checked : box27823_1_gram44.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram42_right = true :=
  Tree.checkToFrom_split_eq box27823_1_gram44_run box27823_1_gram44_left_eq box27823_1_gram44_right_eq box27823_1_gram45_checked box27823_1_gram46_checked

def box27823_1_gram42 : Tree 12 := .split 14 0xa2818271321021a7a281a041215061a8a184849384b143b150b1b031 3 11 (-79841950756729) box27823_1_gram43 box27823_1_gram44
private theorem box27823_1_gram42_checked : box27823_1_gram42.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram41_left = true :=
  Tree.checkToFrom_split_eq box27823_1_gram42_run box27823_1_gram42_left_eq box27823_1_gram42_right_eq box27823_1_gram43_checked box27823_1_gram44_checked

private def box27823_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram41_right.bind (run row27823Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27823_1_gram47_run0 : Option (Grid 12) := box27823_1_gram47_run0Rows.map Grid.ofRows
private theorem box27823_1_gram47_run0_eq : (box27823_1_gram41_right.bind (run row27823Orientation.signs 1 0x43b1)) = box27823_1_gram47_run0 := by decide +kernel

private theorem box27823_1_gram47_run : box27823_1_gram41_right.bind (run row27823Orientation.signs 1 0x43b1) = box27823_1_gram47_run0 :=
  box27823_1_gram47_run0_eq

def box27823_1_gram47 : Tree 12 := .close 1 0x43b1
private theorem box27823_1_gram47_checked : box27823_1_gram47.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram41_right = true :=
  Tree.checkToFrom_close_eq box27823_1_gram47_run (by decide +kernel)

def box27823_1_gram41 : Tree 12 := .split 13 0xa186618464a8849384b143b1b184b481849384b198b3b25343b1 1 11 (144908086424633) box27823_1_gram42 box27823_1_gram47
private theorem box27823_1_gram41_checked : box27823_1_gram41.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram40_left = true :=
  Tree.checkToFrom_split_eq box27823_1_gram41_run box27823_1_gram41_left_eq box27823_1_gram41_right_eq box27823_1_gram42_checked box27823_1_gram47_checked

private def box27823_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_1_gram40_right.bind (run row27823Orientation.signs 2 0x93b898b3))).map Grid.toRows)
private def box27823_1_gram48_run0 : Option (Grid 12) := box27823_1_gram48_run0Rows.map Grid.ofRows
private theorem box27823_1_gram48_run0_eq : (box27823_1_gram40_right.bind (run row27823Orientation.signs 2 0x93b898b3)) = box27823_1_gram48_run0 := by decide +kernel

private theorem box27823_1_gram48_run : box27823_1_gram40_right.bind (run row27823Orientation.signs 2 0x93b898b3) = box27823_1_gram48_run0 :=
  box27823_1_gram48_run0_eq

def box27823_1_gram48 : Tree 12 := .close 2 0x93b898b3
private theorem box27823_1_gram48_checked : box27823_1_gram48.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram40_right = true :=
  Tree.checkToFrom_close_eq box27823_1_gram48_run (by decide +kernel)

def box27823_1_gram40 : Tree 12 := .split 3 0x71b5b781b041 3 11 (-58121545247699) box27823_1_gram41 box27823_1_gram48
private theorem box27823_1_gram40_checked : box27823_1_gram40.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box27823_1_gram40_run box27823_1_gram40_left_eq box27823_1_gram40_right_eq box27823_1_gram41_checked box27823_1_gram48_checked

def box27823_1_gram18 : Tree 12 := .split 1 0xb093 1 11 (104092640699859) box27823_1_gram19 box27823_1_gram40
private theorem box27823_1_gram18_checked : box27823_1_gram18.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27823_1_gram18_run box27823_1_gram18_left_eq box27823_1_gram18_right_eq box27823_1_gram19_checked box27823_1_gram40_checked

def box27823_1_gram0 : Tree 12 := .split 10 0x3210215050212150b1a892b5b352b15261529140 3 11 (-101562356265758) box27823_1_gram1 box27823_1_gram18
private theorem box27823_1_gram0_checked : box27823_1_gram0.checkToFrom row27823Orientation.signs (fun _ => false) box27823_1_start = true :=
  Tree.checkToFrom_split_eq box27823_1_gram0_run box27823_1_gram0_left_eq box27823_1_gram0_right_eq box27823_1_gram1_checked box27823_1_gram18_checked

def box27823_1 : CoherenceTree 12 := .box box27823_1_gram0

theorem box27823_1_checked : box27823_1.withAngles row27823Pattern row27823Orientation.signs row27823Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27823Pattern) (s := row27823Orientation.signs) (cuts := row27823Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27823_1_gram0)
    box27823_1_start_eq box27823_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
