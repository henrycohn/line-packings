module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box01.Bounds

/-! # Gram checks for row 27970 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_1_gram3_run : box27970_1_gram2_left.bind (run row27970Orientation.signs 0 0x0) = box27970_1_gram2_left :=
  run_from_zero row27970Orientation.signs 0 box27970_1_gram2_left

private def box27970_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram2_left 0 0 3 11 (-157065249771695) false).map Grid.toRows)
private def box27970_1_gram3_left : Option (Grid 12) := box27970_1_gram3_leftRows.map Grid.ofRows
private theorem box27970_1_gram3_left_eq : splitChild? row27970Orientation.signs box27970_1_gram2_left 0 0 3 11 (-157065249771695) false = box27970_1_gram3_left := by decide +kernel

private def box27970_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram2_left 0 0 3 11 (-157065249771695) true).map Grid.toRows)
private def box27970_1_gram3_right : Option (Grid 12) := box27970_1_gram3_rightRows.map Grid.ofRows
private theorem box27970_1_gram3_right_eq : splitChild? row27970Orientation.signs box27970_1_gram2_left 0 0 3 11 (-157065249771695) true = box27970_1_gram3_right := by decide +kernel

private def box27970_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram3_left.bind (run row27970Orientation.signs 3 0x8093918398b3))).map Grid.toRows)
private def box27970_1_gram4_run0 : Option (Grid 12) := box27970_1_gram4_run0Rows.map Grid.ofRows
private theorem box27970_1_gram4_run0_eq : (box27970_1_gram3_left.bind (run row27970Orientation.signs 3 0x8093918398b3)) = box27970_1_gram4_run0 := by decide +kernel

private theorem box27970_1_gram4_run : box27970_1_gram3_left.bind (run row27970Orientation.signs 3 0x8093918398b3) = box27970_1_gram4_run0 :=
  box27970_1_gram4_run0_eq

private def box27970_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram4_run0 0 0 1 11 (38411486819982) false).map Grid.toRows)
private def box27970_1_gram4_left : Option (Grid 12) := box27970_1_gram4_leftRows.map Grid.ofRows
private theorem box27970_1_gram4_left_eq : splitChild? row27970Orientation.signs box27970_1_gram4_run0 0 0 1 11 (38411486819982) false = box27970_1_gram4_left := by decide +kernel

private def box27970_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram4_run0 0 0 1 11 (38411486819982) true).map Grid.toRows)
private def box27970_1_gram4_right : Option (Grid 12) := box27970_1_gram4_rightRows.map Grid.ofRows
private theorem box27970_1_gram4_right_eq : splitChild? row27970Orientation.signs box27970_1_gram4_run0 0 0 1 11 (38411486819982) true = box27970_1_gram4_right := by decide +kernel

private def box27970_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram4_left.bind (run row27970Orientation.signs 3 0x63a9b781b451))).map Grid.toRows)
private def box27970_1_gram5_run0 : Option (Grid 12) := box27970_1_gram5_run0Rows.map Grid.ofRows
private theorem box27970_1_gram5_run0_eq : (box27970_1_gram4_left.bind (run row27970Orientation.signs 3 0x63a9b781b451)) = box27970_1_gram5_run0 := by decide +kernel

private theorem box27970_1_gram5_run : box27970_1_gram4_left.bind (run row27970Orientation.signs 3 0x63a9b781b451) = box27970_1_gram5_run0 :=
  box27970_1_gram5_run0_eq

private def box27970_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram5_run0 0 0 3 11 (-180796002362037) false).map Grid.toRows)
private def box27970_1_gram5_left : Option (Grid 12) := box27970_1_gram5_leftRows.map Grid.ofRows
private theorem box27970_1_gram5_left_eq : splitChild? row27970Orientation.signs box27970_1_gram5_run0 0 0 3 11 (-180796002362037) false = box27970_1_gram5_left := by decide +kernel

private def box27970_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram5_run0 0 0 3 11 (-180796002362037) true).map Grid.toRows)
private def box27970_1_gram5_right : Option (Grid 12) := box27970_1_gram5_rightRows.map Grid.ofRows
private theorem box27970_1_gram5_right_eq : splitChild? row27970Orientation.signs box27970_1_gram5_run0 0 0 3 11 (-180796002362037) true = box27970_1_gram5_right := by decide +kernel

private def box27970_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram5_left.bind (run row27970Orientation.signs 19 0x63a9a3b773b563b5b7a375a365a3ba53a753a3b196baa3b9a1b763b4ba74ba53a75373b153b1))).map Grid.toRows)
private def box27970_1_gram6_run0 : Option (Grid 12) := box27970_1_gram6_run0Rows.map Grid.ofRows
private theorem box27970_1_gram6_run0_eq : (box27970_1_gram5_left.bind (run row27970Orientation.signs 19 0x63a9a3b773b563b5b7a375a365a3ba53a753a3b196baa3b9a1b763b4ba74ba53a75373b153b1)) = box27970_1_gram6_run0 := by decide +kernel

private theorem box27970_1_gram6_run : box27970_1_gram5_left.bind (run row27970Orientation.signs 19 0x63a9a3b773b563b5b7a375a365a3ba53a753a3b196baa3b9a1b763b4ba74ba53a75373b153b1) = box27970_1_gram6_run0 :=
  box27970_1_gram6_run0_eq

def box27970_1_gram6 : Tree 12 := .close 19 0x63a9a3b773b563b5b7a375a365a3ba53a753a3b196baa3b9a1b763b4ba74ba53a75373b153b1
private theorem box27970_1_gram6_checked : box27970_1_gram6.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box27970_1_gram6_run (by decide +kernel)

private def box27970_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram5_right.bind (run row27970Orientation.signs 6 0x85939183b08373b898b361b3))).map Grid.toRows)
private def box27970_1_gram7_run0 : Option (Grid 12) := box27970_1_gram7_run0Rows.map Grid.ofRows
private theorem box27970_1_gram7_run0_eq : (box27970_1_gram5_right.bind (run row27970Orientation.signs 6 0x85939183b08373b898b361b3)) = box27970_1_gram7_run0 := by decide +kernel

private theorem box27970_1_gram7_run : box27970_1_gram5_right.bind (run row27970Orientation.signs 6 0x85939183b08373b898b361b3) = box27970_1_gram7_run0 :=
  box27970_1_gram7_run0_eq

private def box27970_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram7_run0 0 0 1 11 (26546110524811) false).map Grid.toRows)
private def box27970_1_gram7_left : Option (Grid 12) := box27970_1_gram7_leftRows.map Grid.ofRows
private theorem box27970_1_gram7_left_eq : splitChild? row27970Orientation.signs box27970_1_gram7_run0 0 0 1 11 (26546110524811) false = box27970_1_gram7_left := by decide +kernel

private def box27970_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram7_run0 0 0 1 11 (26546110524811) true).map Grid.toRows)
private def box27970_1_gram7_right : Option (Grid 12) := box27970_1_gram7_rightRows.map Grid.ofRows
private theorem box27970_1_gram7_right_eq : splitChild? row27970Orientation.signs box27970_1_gram7_run0 0 0 1 11 (26546110524811) true = box27970_1_gram7_right := by decide +kernel

private def box27970_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram7_left.bind (run row27970Orientation.signs 17 0xa0b6ba74607276b170b1b781a0b971b461b4ba74b083a75375b180b1b781b451b031))).map Grid.toRows)
private def box27970_1_gram8_run0 : Option (Grid 12) := box27970_1_gram8_run0Rows.map Grid.ofRows
private theorem box27970_1_gram8_run0_eq : (box27970_1_gram7_left.bind (run row27970Orientation.signs 17 0xa0b6ba74607276b170b1b781a0b971b461b4ba74b083a75375b180b1b781b451b031)) = box27970_1_gram8_run0 := by decide +kernel

private theorem box27970_1_gram8_run : box27970_1_gram7_left.bind (run row27970Orientation.signs 17 0xa0b6ba74607276b170b1b781a0b971b461b4ba74b083a75375b180b1b781b451b031) = box27970_1_gram8_run0 :=
  box27970_1_gram8_run0_eq

def box27970_1_gram8 : Tree 12 := .close 17 0xa0b6ba74607276b170b1b781a0b971b461b4ba74b083a75375b180b1b781b451b031
private theorem box27970_1_gram8_checked : box27970_1_gram8.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box27970_1_gram8_run (by decide +kernel)

private def box27970_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram7_right.bind (run row27970Orientation.signs 32 0x908698a5a57485a375a3a893a7536072706276b175b180b170b160b1b7819681a871a731a1b0a3b9a0b973b8619871b461b4ba74a87491b3b083a75375b184b153b180b1b781b451b031))).map Grid.toRows)
private def box27970_1_gram9_run0 : Option (Grid 12) := box27970_1_gram9_run0Rows.map Grid.ofRows
private theorem box27970_1_gram9_run0_eq : (box27970_1_gram7_right.bind (run row27970Orientation.signs 32 0x908698a5a57485a375a3a893a7536072706276b175b180b170b160b1b7819681a871a731a1b0a3b9a0b973b8619871b461b4ba74a87491b3b083a75375b184b153b180b1b781b451b031)) = box27970_1_gram9_run0 := by decide +kernel

private def box27970_1_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram9_run0.bind (run row27970Orientation.signs 5 0x908698a5a57485a375a3))).map Grid.toRows)
private def box27970_1_gram9_run32 : Option (Grid 12) := box27970_1_gram9_run32Rows.map Grid.ofRows
private theorem box27970_1_gram9_run32_eq : (box27970_1_gram9_run0.bind (run row27970Orientation.signs 5 0x908698a5a57485a375a3)) = box27970_1_gram9_run32 := by decide +kernel

private theorem box27970_1_gram9_run : box27970_1_gram7_right.bind (run row27970Orientation.signs 37 0x908698a5a57485a375a3a893a7536072706276b175b180b170b160b1b7819681a871a731a1b0a3b9a0b973b8619871b461b4ba74a87491b3b083a75375b184b153b180b1b781b451b031) = box27970_1_gram9_run32 :=
  run_from_eq row27970Orientation.signs 32 5 0x908698a5a57485a375a3a893a7536072706276b175b180b170b160b1b7819681a871a731a1b0a3b9a0b973b8619871b461b4ba74a87491b3b083a75375b184b153b180b1b781b451b031 box27970_1_gram9_run0_eq (box27970_1_gram9_run32_eq)

def box27970_1_gram9 : Tree 12 := .close 37 0x908698a5a57485a375a3a893a7536072706276b175b180b170b160b1b7819681a871a731a1b0a3b9a0b973b8619871b461b4ba74a87491b3b083a75375b184b153b180b1b781b451b031
private theorem box27970_1_gram9_checked : box27970_1_gram9.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box27970_1_gram9_run (by decide +kernel)

def box27970_1_gram7 : Tree 12 := .split 6 0x85939183b08373b898b361b3 1 11 (26546110524811) box27970_1_gram8 box27970_1_gram9
private theorem box27970_1_gram7_checked : box27970_1_gram7.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box27970_1_gram7_run box27970_1_gram7_left_eq box27970_1_gram7_right_eq box27970_1_gram8_checked box27970_1_gram9_checked

def box27970_1_gram5 : Tree 12 := .split 3 0x63a9b781b451 3 11 (-180796002362037) box27970_1_gram6 box27970_1_gram7
private theorem box27970_1_gram5_checked : box27970_1_gram5.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box27970_1_gram5_run box27970_1_gram5_left_eq box27970_1_gram5_right_eq box27970_1_gram6_checked box27970_1_gram7_checked

private def box27970_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram4_right.bind (run row27970Orientation.signs 32 0xa062a2b1ba31a3b960b9b2a6a1b4ba74a1b3b083ba53a253a05360b250b1a7918091b78197819681b3415341a1b0a740a3b943b8619896b471b470b497a4ba7498b352b391b3ba93b0835273a753a05375b143b1b781b34194b097b873b875b471b461b484b153b143b150b1b781b451b031))).map Grid.toRows)
private def box27970_1_gram10_run0 : Option (Grid 12) := box27970_1_gram10_run0Rows.map Grid.ofRows
private theorem box27970_1_gram10_run0_eq : (box27970_1_gram4_right.bind (run row27970Orientation.signs 32 0xa062a2b1ba31a3b960b9b2a6a1b4ba74a1b3b083ba53a253a05360b250b1a7918091b78197819681b3415341a1b0a740a3b943b8619896b471b470b497a4ba7498b352b391b3ba93b0835273a753a05375b143b1b781b34194b097b873b875b471b461b484b153b143b150b1b781b451b031)) = box27970_1_gram10_run0 := by decide +kernel

private def box27970_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram10_run0.bind (run row27970Orientation.signs 25 0xa062a2b1ba31a3b960b9b2a6a1b4ba74a1b3b083ba53a253a05360b250b1a7918091b78197819681b3415341a1b0a740a3b9))).map Grid.toRows)
private def box27970_1_gram10_run32 : Option (Grid 12) := box27970_1_gram10_run32Rows.map Grid.ofRows
private theorem box27970_1_gram10_run32_eq : (box27970_1_gram10_run0.bind (run row27970Orientation.signs 25 0xa062a2b1ba31a3b960b9b2a6a1b4ba74a1b3b083ba53a253a05360b250b1a7918091b78197819681b3415341a1b0a740a3b9)) = box27970_1_gram10_run32 := by decide +kernel

private theorem box27970_1_gram10_run : box27970_1_gram4_right.bind (run row27970Orientation.signs 57 0xa062a2b1ba31a3b960b9b2a6a1b4ba74a1b3b083ba53a253a05360b250b1a7918091b78197819681b3415341a1b0a740a3b943b8619896b471b470b497a4ba7498b352b391b3ba93b0835273a753a05375b143b1b781b34194b097b873b875b471b461b484b153b143b150b1b781b451b031) = box27970_1_gram10_run32 :=
  run_from_eq row27970Orientation.signs 32 25 0xa062a2b1ba31a3b960b9b2a6a1b4ba74a1b3b083ba53a253a05360b250b1a7918091b78197819681b3415341a1b0a740a3b943b8619896b471b470b497a4ba7498b352b391b3ba93b0835273a753a05375b143b1b781b34194b097b873b875b471b461b484b153b143b150b1b781b451b031 box27970_1_gram10_run0_eq (box27970_1_gram10_run32_eq)

def box27970_1_gram10 : Tree 12 := .close 57 0xa062a2b1ba31a3b960b9b2a6a1b4ba74a1b3b083ba53a253a05360b250b1a7918091b78197819681b3415341a1b0a740a3b943b8619896b471b470b497a4ba7498b352b391b3ba93b0835273a753a05375b143b1b781b34194b097b873b875b471b461b484b153b143b150b1b781b451b031
private theorem box27970_1_gram10_checked : box27970_1_gram10.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box27970_1_gram10_run (by decide +kernel)

def box27970_1_gram4 : Tree 12 := .split 3 0x8093918398b3 1 11 (38411486819982) box27970_1_gram5 box27970_1_gram10
private theorem box27970_1_gram4_checked : box27970_1_gram4.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box27970_1_gram4_run box27970_1_gram4_left_eq box27970_1_gram4_right_eq box27970_1_gram5_checked box27970_1_gram10_checked

private theorem box27970_1_gram11_run : box27970_1_gram3_right.bind (run row27970Orientation.signs 0 0x0) = box27970_1_gram3_right :=
  run_from_zero row27970Orientation.signs 0 box27970_1_gram3_right

private def box27970_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram3_right 0 0 3 11 (-133334497181353) false).map Grid.toRows)
private def box27970_1_gram11_left : Option (Grid 12) := box27970_1_gram11_leftRows.map Grid.ofRows
private theorem box27970_1_gram11_left_eq : splitChild? row27970Orientation.signs box27970_1_gram3_right 0 0 3 11 (-133334497181353) false = box27970_1_gram11_left := by decide +kernel

private def box27970_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram3_right 0 0 3 11 (-133334497181353) true).map Grid.toRows)
private def box27970_1_gram11_right : Option (Grid 12) := box27970_1_gram11_rightRows.map Grid.ofRows
private theorem box27970_1_gram11_right_eq : splitChild? row27970Orientation.signs box27970_1_gram3_right 0 0 3 11 (-133334497181353) true = box27970_1_gram11_right := by decide +kernel

private def box27970_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram11_left.bind (run row27970Orientation.signs 8 0x61b363b996a5b08365988593809398b3))).map Grid.toRows)
private def box27970_1_gram12_run0 : Option (Grid 12) := box27970_1_gram12_run0Rows.map Grid.ofRows
private theorem box27970_1_gram12_run0_eq : (box27970_1_gram11_left.bind (run row27970Orientation.signs 8 0x61b363b996a5b08365988593809398b3)) = box27970_1_gram12_run0 := by decide +kernel

private theorem box27970_1_gram12_run : box27970_1_gram11_left.bind (run row27970Orientation.signs 8 0x61b363b996a5b08365988593809398b3) = box27970_1_gram12_run0 :=
  box27970_1_gram12_run0_eq

private def box27970_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram12_run0 0 0 1 11 (38411486819982) false).map Grid.toRows)
private def box27970_1_gram12_left : Option (Grid 12) := box27970_1_gram12_leftRows.map Grid.ofRows
private theorem box27970_1_gram12_left_eq : splitChild? row27970Orientation.signs box27970_1_gram12_run0 0 0 1 11 (38411486819982) false = box27970_1_gram12_left := by decide +kernel

private def box27970_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram12_run0 0 0 1 11 (38411486819982) true).map Grid.toRows)
private def box27970_1_gram12_right : Option (Grid 12) := box27970_1_gram12_rightRows.map Grid.ofRows
private theorem box27970_1_gram12_right_eq : splitChild? row27970Orientation.signs box27970_1_gram12_run0 0 0 1 11 (38411486819982) true = box27970_1_gram12_right := by decide +kernel

private def box27970_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram12_left.bind (run row27970Orientation.signs 3 0x73b891b8b781))).map Grid.toRows)
private def box27970_1_gram13_run0 : Option (Grid 12) := box27970_1_gram13_run0Rows.map Grid.ofRows
private theorem box27970_1_gram13_run0_eq : (box27970_1_gram12_left.bind (run row27970Orientation.signs 3 0x73b891b8b781)) = box27970_1_gram13_run0 := by decide +kernel

private theorem box27970_1_gram13_run : box27970_1_gram12_left.bind (run row27970Orientation.signs 3 0x73b891b8b781) = box27970_1_gram13_run0 :=
  box27970_1_gram13_run0_eq

private def box27970_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram13_run0 0 0 1 11 (26546110524811) false).map Grid.toRows)
private def box27970_1_gram13_left : Option (Grid 12) := box27970_1_gram13_leftRows.map Grid.ofRows
private theorem box27970_1_gram13_left_eq : splitChild? row27970Orientation.signs box27970_1_gram13_run0 0 0 1 11 (26546110524811) false = box27970_1_gram13_left := by decide +kernel

private def box27970_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram13_run0 0 0 1 11 (26546110524811) true).map Grid.toRows)
private def box27970_1_gram13_right : Option (Grid 12) := box27970_1_gram13_rightRows.map Grid.ofRows
private theorem box27970_1_gram13_right_eq : splitChild? row27970Orientation.signs box27970_1_gram13_run0 0 0 1 11 (26546110524811) true = box27970_1_gram13_right := by decide +kernel

private def box27970_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram13_left.bind (run row27970Orientation.signs 19 0xa0b6ba74a753607276b175b170b1b781a3b9a09571b461b4ba7481b3a75375b150b1b451b031))).map Grid.toRows)
private def box27970_1_gram14_run0 : Option (Grid 12) := box27970_1_gram14_run0Rows.map Grid.ofRows
private theorem box27970_1_gram14_run0_eq : (box27970_1_gram13_left.bind (run row27970Orientation.signs 19 0xa0b6ba74a753607276b175b170b1b781a3b9a09571b461b4ba7481b3a75375b150b1b451b031)) = box27970_1_gram14_run0 := by decide +kernel

private theorem box27970_1_gram14_run : box27970_1_gram13_left.bind (run row27970Orientation.signs 19 0xa0b6ba74a753607276b175b170b1b781a3b9a09571b461b4ba7481b3a75375b150b1b451b031) = box27970_1_gram14_run0 :=
  box27970_1_gram14_run0_eq

def box27970_1_gram14 : Tree 12 := .close 19 0xa0b6ba74a753607276b175b170b1b781a3b9a09571b461b4ba7481b3a75375b150b1b451b031
private theorem box27970_1_gram14_checked : box27970_1_gram14.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box27970_1_gram14_run (by decide +kernel)

private def box27970_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram13_right.bind (run row27970Orientation.signs 31 0x50b6b0a6ba7465a3ba93a7536372607276b175b173b160b1b7813270a3b973b86198a09571b461b470b4ba7491b361b3a75375b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_1_gram15_run0 : Option (Grid 12) := box27970_1_gram15_run0Rows.map Grid.ofRows
private theorem box27970_1_gram15_run0_eq : (box27970_1_gram13_right.bind (run row27970Orientation.signs 31 0x50b6b0a6ba7465a3ba93a7536372607276b175b173b160b1b7813270a3b973b86198a09571b461b470b4ba7491b361b3a75375b150b140b1b781b451b031)) = box27970_1_gram15_run0 := by decide +kernel

private theorem box27970_1_gram15_run : box27970_1_gram13_right.bind (run row27970Orientation.signs 31 0x50b6b0a6ba7465a3ba93a7536372607276b175b173b160b1b7813270a3b973b86198a09571b461b470b4ba7491b361b3a75375b150b140b1b781b451b031) = box27970_1_gram15_run0 :=
  box27970_1_gram15_run0_eq

def box27970_1_gram15 : Tree 12 := .close 31 0x50b6b0a6ba7465a3ba93a7536372607276b175b173b160b1b7813270a3b973b86198a09571b461b470b4ba7491b361b3a75375b150b140b1b781b451b031
private theorem box27970_1_gram15_checked : box27970_1_gram15.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box27970_1_gram15_run (by decide +kernel)

def box27970_1_gram13 : Tree 12 := .split 3 0x73b891b8b781 1 11 (26546110524811) box27970_1_gram14 box27970_1_gram15
private theorem box27970_1_gram13_checked : box27970_1_gram13.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box27970_1_gram13_run box27970_1_gram13_left_eq box27970_1_gram13_right_eq box27970_1_gram14_checked box27970_1_gram15_checked

private def box27970_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram12_right.bind (run row27970Orientation.signs 32 0x64a863a832a661b561b4a1b365a364a381a350a3ba83a053a07264b1a2b150b143a1a781a87163b9b2a661b5a1b365a3ba93a893a253a78196baa3b963b952b6ba74a874a1b3ba93a893b781a78196baa3b971b4ba74a874a7b3a1b3ba93a893b781a3b971b4ba74a7b3ba93b781a3b973b871b4ba74a7b3ba93b781a3b973b871b4ba74a7b3ba93b781a3b973b871b4ba74b781a74071b470b4b083a05380b150b140b1b781a3b971b4ba74b08380b1b781a74071b470b4b083a05380b150b140b1b78163b471b4b08384b143b180b1b781b451b031))).map Grid.toRows)
private def box27970_1_gram16_run0 : Option (Grid 12) := box27970_1_gram16_run0Rows.map Grid.ofRows
private theorem box27970_1_gram16_run0_eq : (box27970_1_gram12_right.bind (run row27970Orientation.signs 32 0x64a863a832a661b561b4a1b365a364a381a350a3ba83a053a07264b1a2b150b143a1a781a87163b9b2a661b5a1b365a3ba93a893a253a78196baa3b963b952b6ba74a874a1b3ba93a893b781a78196baa3b971b4ba74a874a7b3a1b3ba93a893b781a3b971b4ba74a7b3ba93b781a3b973b871b4ba74a7b3ba93b781a3b973b871b4ba74a7b3ba93b781a3b973b871b4ba74b781a74071b470b4b083a05380b150b140b1b781a3b971b4ba74b08380b1b781a74071b470b4b083a05380b150b140b1b78163b471b4b08384b143b180b1b781b451b031)) = box27970_1_gram16_run0 := by decide +kernel

private def box27970_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram16_run0.bind (run row27970Orientation.signs 32 0x64a863a832a661b561b4a1b365a364a381a350a3ba83a053a07264b1a2b150b143a1a781a87163b9b2a661b5a1b365a3ba93a893a253a78196baa3b963b952b6ba74a874a1b3ba93a893b781a78196baa3b971b4ba74a874a7b3a1b3ba93a893b781a3b971b4ba74a7b3ba93b781a3b973b871b4ba74a7b3ba93b781a3b973b871b4ba74a7b3ba93b781a3b973b871b4ba74b781a740))).map Grid.toRows)
private def box27970_1_gram16_run32 : Option (Grid 12) := box27970_1_gram16_run32Rows.map Grid.ofRows
private theorem box27970_1_gram16_run32_eq : (box27970_1_gram16_run0.bind (run row27970Orientation.signs 32 0x64a863a832a661b561b4a1b365a364a381a350a3ba83a053a07264b1a2b150b143a1a781a87163b9b2a661b5a1b365a3ba93a893a253a78196baa3b963b952b6ba74a874a1b3ba93a893b781a78196baa3b971b4ba74a874a7b3a1b3ba93a893b781a3b971b4ba74a7b3ba93b781a3b973b871b4ba74a7b3ba93b781a3b973b871b4ba74a7b3ba93b781a3b973b871b4ba74b781a740)) = box27970_1_gram16_run32 := by decide +kernel

private def box27970_1_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram16_run32.bind (run row27970Orientation.signs 32 0x64a863a832a661b561b4a1b365a364a381a350a3ba83a053a07264b1a2b150b143a1a781a87163b9b2a661b5a1b365a3ba93a893a253a78196baa3b963b952b6ba74a874a1b3ba93a893b781a78196baa3b971b4ba74))).map Grid.toRows)
private def box27970_1_gram16_run64 : Option (Grid 12) := box27970_1_gram16_run64Rows.map Grid.ofRows
private theorem box27970_1_gram16_run64_eq : (box27970_1_gram16_run32.bind (run row27970Orientation.signs 32 0x64a863a832a661b561b4a1b365a364a381a350a3ba83a053a07264b1a2b150b143a1a781a87163b9b2a661b5a1b365a3ba93a893a253a78196baa3b963b952b6ba74a874a1b3ba93a893b781a78196baa3b971b4ba74)) = box27970_1_gram16_run64 := by decide +kernel

private def box27970_1_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram16_run64.bind (run row27970Orientation.signs 11 0x64a863a832a661b561b4a1b365a364a381a350a3ba83))).map Grid.toRows)
private def box27970_1_gram16_run96 : Option (Grid 12) := box27970_1_gram16_run96Rows.map Grid.ofRows
private theorem box27970_1_gram16_run96_eq : (box27970_1_gram16_run64.bind (run row27970Orientation.signs 11 0x64a863a832a661b561b4a1b365a364a381a350a3ba83)) = box27970_1_gram16_run96 := by decide +kernel

private theorem box27970_1_gram16_run : box27970_1_gram12_right.bind (run row27970Orientation.signs 107 0x64a863a832a661b561b4a1b365a364a381a350a3ba83a053a07264b1a2b150b143a1a781a87163b9b2a661b5a1b365a3ba93a893a253a78196baa3b963b952b6ba74a874a1b3ba93a893b781a78196baa3b971b4ba74a874a7b3a1b3ba93a893b781a3b971b4ba74a7b3ba93b781a3b973b871b4ba74a7b3ba93b781a3b973b871b4ba74a7b3ba93b781a3b973b871b4ba74b781a74071b470b4b083a05380b150b140b1b781a3b971b4ba74b08380b1b781a74071b470b4b083a05380b150b140b1b78163b471b4b08384b143b180b1b781b451b031) = box27970_1_gram16_run96 :=
  run_from_eq row27970Orientation.signs 32 75 0x64a863a832a661b561b4a1b365a364a381a350a3ba83a053a07264b1a2b150b143a1a781a87163b9b2a661b5a1b365a3ba93a893a253a78196baa3b963b952b6ba74a874a1b3ba93a893b781a78196baa3b971b4ba74a874a7b3a1b3ba93a893b781a3b971b4ba74a7b3ba93b781a3b973b871b4ba74a7b3ba93b781a3b973b871b4ba74a7b3ba93b781a3b973b871b4ba74b781a74071b470b4b083a05380b150b140b1b781a3b971b4ba74b08380b1b781a74071b470b4b083a05380b150b140b1b78163b471b4b08384b143b180b1b781b451b031 box27970_1_gram16_run0_eq (run_from_eq row27970Orientation.signs 32 43 0x64a863a832a661b561b4a1b365a364a381a350a3ba83a053a07264b1a2b150b143a1a781a87163b9b2a661b5a1b365a3ba93a893a253a78196baa3b963b952b6ba74a874a1b3ba93a893b781a78196baa3b971b4ba74a874a7b3a1b3ba93a893b781a3b971b4ba74a7b3ba93b781a3b973b871b4ba74a7b3ba93b781a3b973b871b4ba74a7b3ba93b781a3b973b871b4ba74b781a740 box27970_1_gram16_run32_eq (run_from_eq row27970Orientation.signs 32 11 0x64a863a832a661b561b4a1b365a364a381a350a3ba83a053a07264b1a2b150b143a1a781a87163b9b2a661b5a1b365a3ba93a893a253a78196baa3b963b952b6ba74a874a1b3ba93a893b781a78196baa3b971b4ba74 box27970_1_gram16_run64_eq (box27970_1_gram16_run96_eq)))

private def box27970_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram16_run96 0 0 1 11 (50276863115153) false).map Grid.toRows)
private def box27970_1_gram16_left : Option (Grid 12) := box27970_1_gram16_leftRows.map Grid.ofRows
private theorem box27970_1_gram16_left_eq : splitChild? row27970Orientation.signs box27970_1_gram16_run96 0 0 1 11 (50276863115153) false = box27970_1_gram16_left := by decide +kernel

private def box27970_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram16_run96 0 0 1 11 (50276863115153) true).map Grid.toRows)
private def box27970_1_gram16_right : Option (Grid 12) := box27970_1_gram16_rightRows.map Grid.ofRows
private theorem box27970_1_gram16_right_eq : splitChild? row27970Orientation.signs box27970_1_gram16_run96 0 0 1 11 (50276863115153) true = box27970_1_gram16_right := by decide +kernel

private def box27970_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram16_left.bind (run row27970Orientation.signs 16 0xa086806480a360a2a072607276b170b140b1b781a781a281a8718271b0312130))).map Grid.toRows)
private def box27970_1_gram17_run0 : Option (Grid 12) := box27970_1_gram17_run0Rows.map Grid.ofRows
private theorem box27970_1_gram17_run0_eq : (box27970_1_gram16_left.bind (run row27970Orientation.signs 16 0xa086806480a360a2a072607276b170b140b1b781a781a281a8718271b0312130)) = box27970_1_gram17_run0 := by decide +kernel

private theorem box27970_1_gram17_run : box27970_1_gram16_left.bind (run row27970Orientation.signs 16 0xa086806480a360a2a072607276b170b140b1b781a781a281a8718271b0312130) = box27970_1_gram17_run0 :=
  box27970_1_gram17_run0_eq

def box27970_1_gram17 : Tree 12 := .close 16 0xa086806480a360a2a072607276b170b140b1b781a781a281a8718271b0312130
private theorem box27970_1_gram17_checked : box27970_1_gram17.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box27970_1_gram17_run (by decide +kernel)

private def box27970_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram16_right.bind (run row27970Orientation.signs 18 0xb064b0a360a3a05360a2a072607276b170b150b1b781a781a281a8718271b051b0312130))).map Grid.toRows)
private def box27970_1_gram18_run0 : Option (Grid 12) := box27970_1_gram18_run0Rows.map Grid.ofRows
private theorem box27970_1_gram18_run0_eq : (box27970_1_gram16_right.bind (run row27970Orientation.signs 18 0xb064b0a360a3a05360a2a072607276b170b150b1b781a781a281a8718271b051b0312130)) = box27970_1_gram18_run0 := by decide +kernel

private theorem box27970_1_gram18_run : box27970_1_gram16_right.bind (run row27970Orientation.signs 18 0xb064b0a360a3a05360a2a072607276b170b150b1b781a781a281a8718271b051b0312130) = box27970_1_gram18_run0 :=
  box27970_1_gram18_run0_eq

def box27970_1_gram18 : Tree 12 := .close 18 0xb064b0a360a3a05360a2a072607276b170b150b1b781a781a281a8718271b051b0312130
private theorem box27970_1_gram18_checked : box27970_1_gram18.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box27970_1_gram18_run (by decide +kernel)

def box27970_1_gram16 : Tree 12 := .split 107 0x64a863a832a661b561b4a1b365a364a381a350a3ba83a053a07264b1a2b150b143a1a781a87163b9b2a661b5a1b365a3ba93a893a253a78196baa3b963b952b6ba74a874a1b3ba93a893b781a78196baa3b971b4ba74a874a7b3a1b3ba93a893b781a3b971b4ba74a7b3ba93b781a3b973b871b4ba74a7b3ba93b781a3b973b871b4ba74a7b3ba93b781a3b973b871b4ba74b781a74071b470b4b083a05380b150b140b1b781a3b971b4ba74b08380b1b781a74071b470b4b083a05380b150b140b1b78163b471b4b08384b143b180b1b781b451b031 1 11 (50276863115153) box27970_1_gram17 box27970_1_gram18
private theorem box27970_1_gram16_checked : box27970_1_gram16.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box27970_1_gram16_run box27970_1_gram16_left_eq box27970_1_gram16_right_eq box27970_1_gram17_checked box27970_1_gram18_checked

def box27970_1_gram12 : Tree 12 := .split 8 0x61b363b996a5b08365988593809398b3 1 11 (38411486819982) box27970_1_gram13 box27970_1_gram16
private theorem box27970_1_gram12_checked : box27970_1_gram12.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box27970_1_gram12_run box27970_1_gram12_left_eq box27970_1_gram12_right_eq box27970_1_gram13_checked box27970_1_gram16_checked

private def box27970_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram11_right.bind (run row27970Orientation.signs 3 0xb083809398b3))).map Grid.toRows)
private def box27970_1_gram19_run0 : Option (Grid 12) := box27970_1_gram19_run0Rows.map Grid.ofRows
private theorem box27970_1_gram19_run0_eq : (box27970_1_gram11_right.bind (run row27970Orientation.signs 3 0xb083809398b3)) = box27970_1_gram19_run0 := by decide +kernel

private theorem box27970_1_gram19_run : box27970_1_gram11_right.bind (run row27970Orientation.signs 3 0xb083809398b3) = box27970_1_gram19_run0 :=
  box27970_1_gram19_run0_eq

private def box27970_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram19_run0 0 0 1 11 (38411486819982) false).map Grid.toRows)
private def box27970_1_gram19_left : Option (Grid 12) := box27970_1_gram19_leftRows.map Grid.ofRows
private theorem box27970_1_gram19_left_eq : splitChild? row27970Orientation.signs box27970_1_gram19_run0 0 0 1 11 (38411486819982) false = box27970_1_gram19_left := by decide +kernel

private def box27970_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram19_run0 0 0 1 11 (38411486819982) true).map Grid.toRows)
private def box27970_1_gram19_right : Option (Grid 12) := box27970_1_gram19_rightRows.map Grid.ofRows
private theorem box27970_1_gram19_right_eq : splitChild? row27970Orientation.signs box27970_1_gram19_run0 0 0 1 11 (38411486819982) true = box27970_1_gram19_right := by decide +kernel

private def box27970_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram19_left.bind (run row27970Orientation.signs 27 0x60838063607286b163b176816130632063b9809660729681768161b091b861b88193607270b1b781768191b8819391b361b091b8b031))).map Grid.toRows)
private def box27970_1_gram20_run0 : Option (Grid 12) := box27970_1_gram20_run0Rows.map Grid.ofRows
private theorem box27970_1_gram20_run0_eq : (box27970_1_gram19_left.bind (run row27970Orientation.signs 27 0x60838063607286b163b176816130632063b9809660729681768161b091b861b88193607270b1b781768191b8819391b361b091b8b031)) = box27970_1_gram20_run0 := by decide +kernel

private theorem box27970_1_gram20_run : box27970_1_gram19_left.bind (run row27970Orientation.signs 27 0x60838063607286b163b176816130632063b9809660729681768161b091b861b88193607270b1b781768191b8819391b361b091b8b031) = box27970_1_gram20_run0 :=
  box27970_1_gram20_run0_eq

def box27970_1_gram20 : Tree 12 := .close 27 0x60838063607286b163b176816130632063b9809660729681768161b091b861b88193607270b1b781768191b8819391b361b091b8b031
private theorem box27970_1_gram20_checked : box27970_1_gram20.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box27970_1_gram20_run (by decide +kernel)

private def box27970_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram19_right.bind (run row27970Orientation.signs 14 0x71b4b78171b4b78163b973b896b471b4b78194b043b884b1b451b031))).map Grid.toRows)
private def box27970_1_gram21_run0 : Option (Grid 12) := box27970_1_gram21_run0Rows.map Grid.ofRows
private theorem box27970_1_gram21_run0_eq : (box27970_1_gram19_right.bind (run row27970Orientation.signs 14 0x71b4b78171b4b78163b973b896b471b4b78194b043b884b1b451b031)) = box27970_1_gram21_run0 := by decide +kernel

private theorem box27970_1_gram21_run : box27970_1_gram19_right.bind (run row27970Orientation.signs 14 0x71b4b78171b4b78163b973b896b471b4b78194b043b884b1b451b031) = box27970_1_gram21_run0 :=
  box27970_1_gram21_run0_eq

private def box27970_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram21_run0 0 0 3 11 (-121469120886182) false).map Grid.toRows)
private def box27970_1_gram21_left : Option (Grid 12) := box27970_1_gram21_leftRows.map Grid.ofRows
private theorem box27970_1_gram21_left_eq : splitChild? row27970Orientation.signs box27970_1_gram21_run0 0 0 3 11 (-121469120886182) false = box27970_1_gram21_left := by decide +kernel

private def box27970_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram21_run0 0 0 3 11 (-121469120886182) true).map Grid.toRows)
private def box27970_1_gram21_right : Option (Grid 12) := box27970_1_gram21_rightRows.map Grid.ofRows
private theorem box27970_1_gram21_right_eq : splitChild? row27970Orientation.signs box27970_1_gram21_run0 0 0 3 11 (-121469120886182) true = box27970_1_gram21_right := by decide +kernel

private def box27970_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram21_left.bind (run row27970Orientation.signs 24 0x706276b160b1b78161b08193607276b170b1b781b03171b461b491b3b04343b1b78143b891b8619898b391b381b361b3))).map Grid.toRows)
private def box27970_1_gram22_run0 : Option (Grid 12) := box27970_1_gram22_run0Rows.map Grid.ofRows
private theorem box27970_1_gram22_run0_eq : (box27970_1_gram21_left.bind (run row27970Orientation.signs 24 0x706276b160b1b78161b08193607276b170b1b781b03171b461b491b3b04343b1b78143b891b8619898b391b381b361b3)) = box27970_1_gram22_run0 := by decide +kernel

private theorem box27970_1_gram22_run : box27970_1_gram21_left.bind (run row27970Orientation.signs 24 0x706276b160b1b78161b08193607276b170b1b781b03171b461b491b3b04343b1b78143b891b8619898b391b381b361b3) = box27970_1_gram22_run0 :=
  box27970_1_gram22_run0_eq

def box27970_1_gram22 : Tree 12 := .close 24 0x706276b160b1b78161b08193607276b170b1b781b03171b461b491b3b04343b1b78143b891b8619898b391b381b361b3
private theorem box27970_1_gram22_checked : box27970_1_gram22.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box27970_1_gram22_run (by decide +kernel)

private def box27970_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram21_right.bind (run row27970Orientation.signs 27 0xa0b6ba74a7b3ba93a043607276b173b170b160b1b78161b0a3b96198a09596b471b498b394b391b381b361b3ba4343b140b1b781b031))).map Grid.toRows)
private def box27970_1_gram23_run0 : Option (Grid 12) := box27970_1_gram23_run0Rows.map Grid.ofRows
private theorem box27970_1_gram23_run0_eq : (box27970_1_gram21_right.bind (run row27970Orientation.signs 27 0xa0b6ba74a7b3ba93a043607276b173b170b160b1b78161b0a3b96198a09596b471b498b394b391b381b361b3ba4343b140b1b781b031)) = box27970_1_gram23_run0 := by decide +kernel

private theorem box27970_1_gram23_run : box27970_1_gram21_right.bind (run row27970Orientation.signs 27 0xa0b6ba74a7b3ba93a043607276b173b170b160b1b78161b0a3b96198a09596b471b498b394b391b381b361b3ba4343b140b1b781b031) = box27970_1_gram23_run0 :=
  box27970_1_gram23_run0_eq

def box27970_1_gram23 : Tree 12 := .close 27 0xa0b6ba74a7b3ba93a043607276b173b170b160b1b78161b0a3b96198a09596b471b498b394b391b381b361b3ba4343b140b1b781b031
private theorem box27970_1_gram23_checked : box27970_1_gram23.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box27970_1_gram23_run (by decide +kernel)

def box27970_1_gram21 : Tree 12 := .split 14 0x71b4b78171b4b78163b973b896b471b4b78194b043b884b1b451b031 3 11 (-121469120886182) box27970_1_gram22 box27970_1_gram23
private theorem box27970_1_gram21_checked : box27970_1_gram21.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box27970_1_gram21_run box27970_1_gram21_left_eq box27970_1_gram21_right_eq box27970_1_gram22_checked box27970_1_gram23_checked

def box27970_1_gram19 : Tree 12 := .split 3 0xb083809398b3 1 11 (38411486819982) box27970_1_gram20 box27970_1_gram21
private theorem box27970_1_gram19_checked : box27970_1_gram19.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box27970_1_gram19_run box27970_1_gram19_left_eq box27970_1_gram19_right_eq box27970_1_gram20_checked box27970_1_gram21_checked

def box27970_1_gram11 : Tree 12 := .split 0 0x0 3 11 (-133334497181353) box27970_1_gram12 box27970_1_gram19
private theorem box27970_1_gram11_checked : box27970_1_gram11.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box27970_1_gram11_run box27970_1_gram11_left_eq box27970_1_gram11_right_eq box27970_1_gram12_checked box27970_1_gram19_checked

def box27970_1_gram3 : Tree 12 := .split 0 0x0 3 11 (-157065249771695) box27970_1_gram4 box27970_1_gram11
theorem box27970_1_gram3_checked : box27970_1_gram3.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box27970_1_gram3_run box27970_1_gram3_left_eq box27970_1_gram3_right_eq box27970_1_gram4_checked box27970_1_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
