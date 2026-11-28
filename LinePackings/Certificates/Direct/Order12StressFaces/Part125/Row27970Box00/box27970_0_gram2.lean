module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box00.Bounds

/-! # Gram checks for row 27970 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_0_gram2_run : box27970_0_gram1_left.bind (run row27970Orientation.signs 0 0x0) = box27970_0_gram1_left :=
  run_from_zero row27970Orientation.signs 0 box27970_0_gram1_left

private def box27970_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram1_left 0 0 1 11 (61246738316794) false).map Grid.toRows)
private def box27970_0_gram2_left : Option (Grid 12) := box27970_0_gram2_leftRows.map Grid.ofRows
private theorem box27970_0_gram2_left_eq : splitChild? row27970Orientation.signs box27970_0_gram1_left 0 0 1 11 (61246738316794) false = box27970_0_gram2_left := by decide +kernel

private def box27970_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram1_left 0 0 1 11 (61246738316794) true).map Grid.toRows)
private def box27970_0_gram2_right : Option (Grid 12) := box27970_0_gram2_rightRows.map Grid.ofRows
private theorem box27970_0_gram2_right_eq : splitChild? row27970Orientation.signs box27970_0_gram1_left 0 0 1 11 (61246738316794) true = box27970_0_gram2_right := by decide +kernel

private theorem box27970_0_gram3_run : box27970_0_gram2_left.bind (run row27970Orientation.signs 0 0x0) = box27970_0_gram2_left :=
  run_from_zero row27970Orientation.signs 0 box27970_0_gram2_left

private def box27970_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram2_left 0 0 3 11 (-156520458802562) false).map Grid.toRows)
private def box27970_0_gram3_left : Option (Grid 12) := box27970_0_gram3_leftRows.map Grid.ofRows
private theorem box27970_0_gram3_left_eq : splitChild? row27970Orientation.signs box27970_0_gram2_left 0 0 3 11 (-156520458802562) false = box27970_0_gram3_left := by decide +kernel

private def box27970_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram2_left 0 0 3 11 (-156520458802562) true).map Grid.toRows)
private def box27970_0_gram3_right : Option (Grid 12) := box27970_0_gram3_rightRows.map Grid.ofRows
private theorem box27970_0_gram3_right_eq : splitChild? row27970Orientation.signs box27970_0_gram2_left 0 0 3 11 (-156520458802562) true = box27970_0_gram3_right := by decide +kernel

private def box27970_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram3_left.bind (run row27970Orientation.signs 6 0x63a9a893b0838593809398b3))).map Grid.toRows)
private def box27970_0_gram4_run0 : Option (Grid 12) := box27970_0_gram4_run0Rows.map Grid.ofRows
private theorem box27970_0_gram4_run0_eq : (box27970_0_gram3_left.bind (run row27970Orientation.signs 6 0x63a9a893b0838593809398b3)) = box27970_0_gram4_run0 := by decide +kernel

private theorem box27970_0_gram4_run : box27970_0_gram3_left.bind (run row27970Orientation.signs 6 0x63a9a893b0838593809398b3) = box27970_0_gram4_run0 :=
  box27970_0_gram4_run0_eq

private def box27970_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram4_run0 0 0 1 11 (37428308195352) false).map Grid.toRows)
private def box27970_0_gram4_left : Option (Grid 12) := box27970_0_gram4_leftRows.map Grid.ofRows
private theorem box27970_0_gram4_left_eq : splitChild? row27970Orientation.signs box27970_0_gram4_run0 0 0 1 11 (37428308195352) false = box27970_0_gram4_left := by decide +kernel

private def box27970_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram4_run0 0 0 1 11 (37428308195352) true).map Grid.toRows)
private def box27970_0_gram4_right : Option (Grid 12) := box27970_0_gram4_rightRows.map Grid.ofRows
private theorem box27970_0_gram4_right_eq : splitChild? row27970Orientation.signs box27970_0_gram4_run0 0 0 1 11 (37428308195352) true = box27970_0_gram4_right := by decide +kernel

private def box27970_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram4_left.bind (run row27970Orientation.signs 2 0xb781b451))).map Grid.toRows)
private def box27970_0_gram5_run0 : Option (Grid 12) := box27970_0_gram5_run0Rows.map Grid.ofRows
private theorem box27970_0_gram5_run0_eq : (box27970_0_gram4_left.bind (run row27970Orientation.signs 2 0xb781b451)) = box27970_0_gram5_run0 := by decide +kernel

private theorem box27970_0_gram5_run : box27970_0_gram4_left.bind (run row27970Orientation.signs 2 0xb781b451) = box27970_0_gram5_run0 :=
  box27970_0_gram5_run0_eq

private def box27970_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram5_run0 0 0 3 11 (-180338888924004) false).map Grid.toRows)
private def box27970_0_gram5_left : Option (Grid 12) := box27970_0_gram5_leftRows.map Grid.ofRows
private theorem box27970_0_gram5_left_eq : splitChild? row27970Orientation.signs box27970_0_gram5_run0 0 0 3 11 (-180338888924004) false = box27970_0_gram5_left := by decide +kernel

private def box27970_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram5_run0 0 0 3 11 (-180338888924004) true).map Grid.toRows)
private def box27970_0_gram5_right : Option (Grid 12) := box27970_0_gram5_rightRows.map Grid.ofRows
private theorem box27970_0_gram5_right_eq : splitChild? row27970Orientation.signs box27970_0_gram5_run0 0 0 3 11 (-180338888924004) true = box27970_0_gram5_right := by decide +kernel

private def box27970_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram5_left.bind (run row27970Orientation.signs 13 0xa37171baa1b773b5a1b375a3ba53a3b9ba74ba53a75373b153b1))).map Grid.toRows)
private def box27970_0_gram6_run0 : Option (Grid 12) := box27970_0_gram6_run0Rows.map Grid.ofRows
private theorem box27970_0_gram6_run0_eq : (box27970_0_gram5_left.bind (run row27970Orientation.signs 13 0xa37171baa1b773b5a1b375a3ba53a3b9ba74ba53a75373b153b1)) = box27970_0_gram6_run0 := by decide +kernel

private theorem box27970_0_gram6_run : box27970_0_gram5_left.bind (run row27970Orientation.signs 13 0xa37171baa1b773b5a1b375a3ba53a3b9ba74ba53a75373b153b1) = box27970_0_gram6_run0 :=
  box27970_0_gram6_run0_eq

def box27970_0_gram6 : Tree 12 := .close 13 0xa37171baa1b773b5a1b375a3ba53a3b9ba74ba53a75373b153b1
private theorem box27970_0_gram6_checked : box27970_0_gram6.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box27970_0_gram6_run (by decide +kernel)

private def box27970_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram5_right.bind (run row27970Orientation.signs 9 0x9183b08396b873b8619898b391b361b3ba93))).map Grid.toRows)
private def box27970_0_gram7_run0 : Option (Grid 12) := box27970_0_gram7_run0Rows.map Grid.ofRows
private theorem box27970_0_gram7_run0_eq : (box27970_0_gram5_right.bind (run row27970Orientation.signs 9 0x9183b08396b873b8619898b391b361b3ba93)) = box27970_0_gram7_run0 := by decide +kernel

private theorem box27970_0_gram7_run : box27970_0_gram5_right.bind (run row27970Orientation.signs 9 0x9183b08396b873b8619898b391b361b3ba93) = box27970_0_gram7_run0 :=
  box27970_0_gram7_run0_eq

private def box27970_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram7_run0 0 0 1 11 (25519093134631) false).map Grid.toRows)
private def box27970_0_gram7_left : Option (Grid 12) := box27970_0_gram7_leftRows.map Grid.ofRows
private theorem box27970_0_gram7_left_eq : splitChild? row27970Orientation.signs box27970_0_gram7_run0 0 0 1 11 (25519093134631) false = box27970_0_gram7_left := by decide +kernel

private def box27970_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram7_run0 0 0 1 11 (25519093134631) true).map Grid.toRows)
private def box27970_0_gram7_right : Option (Grid 12) := box27970_0_gram7_rightRows.map Grid.ofRows
private theorem box27970_0_gram7_right_eq : splitChild? row27970Orientation.signs box27970_0_gram7_run0 0 0 1 11 (25519093134631) true = box27970_0_gram7_right := by decide +kernel

private def box27970_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram7_left.bind (run row27970Orientation.signs 15 0xa0b6607276b170b1b781a0b971b461b4ba74b083a75375b180b1b451b031))).map Grid.toRows)
private def box27970_0_gram8_run0 : Option (Grid 12) := box27970_0_gram8_run0Rows.map Grid.ofRows
private theorem box27970_0_gram8_run0_eq : (box27970_0_gram7_left.bind (run row27970Orientation.signs 15 0xa0b6607276b170b1b781a0b971b461b4ba74b083a75375b180b1b451b031)) = box27970_0_gram8_run0 := by decide +kernel

private theorem box27970_0_gram8_run : box27970_0_gram7_left.bind (run row27970Orientation.signs 15 0xa0b6607276b170b1b781a0b971b461b4ba74b083a75375b180b1b451b031) = box27970_0_gram8_run0 :=
  box27970_0_gram8_run0_eq

def box27970_0_gram8 : Tree 12 := .close 15 0xa0b6607276b170b1b781a0b971b461b4ba74b083a75375b180b1b451b031
private theorem box27970_0_gram8_checked : box27970_0_gram8.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box27970_0_gram8_run (by decide +kernel)

private def box27970_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram7_right.bind (run row27970Orientation.signs 32 0x80a3a893a0838063a0726072706276b180b170b160b1b781a781a281a871a1b0a3b9a0b963a96198a895a39563b471b461b4ba74a87491b3b083a75375b184b164b153b143b180b1b781b451b031))).map Grid.toRows)
private def box27970_0_gram9_run0 : Option (Grid 12) := box27970_0_gram9_run0Rows.map Grid.ofRows
private theorem box27970_0_gram9_run0_eq : (box27970_0_gram7_right.bind (run row27970Orientation.signs 32 0x80a3a893a0838063a0726072706276b180b170b160b1b781a781a281a871a1b0a3b9a0b963a96198a895a39563b471b461b4ba74a87491b3b083a75375b184b164b153b143b180b1b781b451b031)) = box27970_0_gram9_run0 := by decide +kernel

private def box27970_0_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram9_run0.bind (run row27970Orientation.signs 7 0x80a3a893a0838063a07260727062))).map Grid.toRows)
private def box27970_0_gram9_run32 : Option (Grid 12) := box27970_0_gram9_run32Rows.map Grid.ofRows
private theorem box27970_0_gram9_run32_eq : (box27970_0_gram9_run0.bind (run row27970Orientation.signs 7 0x80a3a893a0838063a07260727062)) = box27970_0_gram9_run32 := by decide +kernel

private theorem box27970_0_gram9_run : box27970_0_gram7_right.bind (run row27970Orientation.signs 39 0x80a3a893a0838063a0726072706276b180b170b160b1b781a781a281a871a1b0a3b9a0b963a96198a895a39563b471b461b4ba74a87491b3b083a75375b184b164b153b143b180b1b781b451b031) = box27970_0_gram9_run32 :=
  run_from_eq row27970Orientation.signs 32 7 0x80a3a893a0838063a0726072706276b180b170b160b1b781a781a281a871a1b0a3b9a0b963a96198a895a39563b471b461b4ba74a87491b3b083a75375b184b164b153b143b180b1b781b451b031 box27970_0_gram9_run0_eq (box27970_0_gram9_run32_eq)

def box27970_0_gram9 : Tree 12 := .close 39 0x80a3a893a0838063a0726072706276b180b170b160b1b781a781a281a871a1b0a3b9a0b963a96198a895a39563b471b461b4ba74a87491b3b083a75375b184b164b153b143b180b1b781b451b031
private theorem box27970_0_gram9_checked : box27970_0_gram9.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box27970_0_gram9_run (by decide +kernel)

def box27970_0_gram7 : Tree 12 := .split 9 0x9183b08396b873b8619898b391b361b3ba93 1 11 (25519093134631) box27970_0_gram8 box27970_0_gram9
private theorem box27970_0_gram7_checked : box27970_0_gram7.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box27970_0_gram7_run box27970_0_gram7_left_eq box27970_0_gram7_right_eq box27970_0_gram8_checked box27970_0_gram9_checked

def box27970_0_gram5 : Tree 12 := .split 2 0xb781b451 3 11 (-180338888924004) box27970_0_gram6 box27970_0_gram7
private theorem box27970_0_gram5_checked : box27970_0_gram5.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box27970_0_gram5_run box27970_0_gram5_left_eq box27970_0_gram5_right_eq box27970_0_gram6_checked box27970_0_gram7_checked

private def box27970_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram4_right.bind (run row27970Orientation.signs 32 0xa062a2b1ba31a3b960b9b2a6ba74a1b3b083ba53a253a05380b150b1a7819681b3415341a731a1b0a3b943b86198a89571b461b4ba74a87498b352b391b3ba93b0835273a75375b164b143b1b781b34173b8619875b471b480b491b361b3a05360b284b143b150b1b781b451b031))).map Grid.toRows)
private def box27970_0_gram10_run0 : Option (Grid 12) := box27970_0_gram10_run0Rows.map Grid.ofRows
private theorem box27970_0_gram10_run0_eq : (box27970_0_gram4_right.bind (run row27970Orientation.signs 32 0xa062a2b1ba31a3b960b9b2a6ba74a1b3b083ba53a253a05380b150b1a7819681b3415341a731a1b0a3b943b86198a89571b461b4ba74a87498b352b391b3ba93b0835273a75375b164b143b1b781b34173b8619875b471b480b491b361b3a05360b284b143b150b1b781b451b031)) = box27970_0_gram10_run0 := by decide +kernel

private def box27970_0_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram10_run0.bind (run row27970Orientation.signs 23 0xa062a2b1ba31a3b960b9b2a6ba74a1b3b083ba53a253a05380b150b1a7819681b3415341a731a1b0a3b943b86198))).map Grid.toRows)
private def box27970_0_gram10_run32 : Option (Grid 12) := box27970_0_gram10_run32Rows.map Grid.ofRows
private theorem box27970_0_gram10_run32_eq : (box27970_0_gram10_run0.bind (run row27970Orientation.signs 23 0xa062a2b1ba31a3b960b9b2a6ba74a1b3b083ba53a253a05380b150b1a7819681b3415341a731a1b0a3b943b86198)) = box27970_0_gram10_run32 := by decide +kernel

private theorem box27970_0_gram10_run : box27970_0_gram4_right.bind (run row27970Orientation.signs 55 0xa062a2b1ba31a3b960b9b2a6ba74a1b3b083ba53a253a05380b150b1a7819681b3415341a731a1b0a3b943b86198a89571b461b4ba74a87498b352b391b3ba93b0835273a75375b164b143b1b781b34173b8619875b471b480b491b361b3a05360b284b143b150b1b781b451b031) = box27970_0_gram10_run32 :=
  run_from_eq row27970Orientation.signs 32 23 0xa062a2b1ba31a3b960b9b2a6ba74a1b3b083ba53a253a05380b150b1a7819681b3415341a731a1b0a3b943b86198a89571b461b4ba74a87498b352b391b3ba93b0835273a75375b164b143b1b781b34173b8619875b471b480b491b361b3a05360b284b143b150b1b781b451b031 box27970_0_gram10_run0_eq (box27970_0_gram10_run32_eq)

def box27970_0_gram10 : Tree 12 := .close 55 0xa062a2b1ba31a3b960b9b2a6ba74a1b3b083ba53a253a05380b150b1a7819681b3415341a731a1b0a3b943b86198a89571b461b4ba74a87498b352b391b3ba93b0835273a75375b164b143b1b781b34173b8619875b471b480b491b361b3a05360b284b143b150b1b781b451b031
private theorem box27970_0_gram10_checked : box27970_0_gram10.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box27970_0_gram10_run (by decide +kernel)

def box27970_0_gram4 : Tree 12 := .split 6 0x63a9a893b0838593809398b3 1 11 (37428308195352) box27970_0_gram5 box27970_0_gram10
private theorem box27970_0_gram4_checked : box27970_0_gram4.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box27970_0_gram4_run box27970_0_gram4_left_eq box27970_0_gram4_right_eq box27970_0_gram5_checked box27970_0_gram10_checked

private theorem box27970_0_gram11_run : box27970_0_gram3_right.bind (run row27970Orientation.signs 0 0x0) = box27970_0_gram3_right :=
  run_from_zero row27970Orientation.signs 0 box27970_0_gram3_right

private def box27970_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram3_right 0 0 1 11 (37428308195352) false).map Grid.toRows)
private def box27970_0_gram11_left : Option (Grid 12) := box27970_0_gram11_leftRows.map Grid.ofRows
private theorem box27970_0_gram11_left_eq : splitChild? row27970Orientation.signs box27970_0_gram3_right 0 0 1 11 (37428308195352) false = box27970_0_gram11_left := by decide +kernel

private def box27970_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram3_right 0 0 1 11 (37428308195352) true).map Grid.toRows)
private def box27970_0_gram11_right : Option (Grid 12) := box27970_0_gram11_rightRows.map Grid.ofRows
private theorem box27970_0_gram11_right_eq : splitChild? row27970Orientation.signs box27970_0_gram3_right 0 0 1 11 (37428308195352) true = box27970_0_gram11_right := by decide +kernel

private def box27970_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram11_left.bind (run row27970Orientation.signs 2 0xb781b451))).map Grid.toRows)
private def box27970_0_gram12_run0 : Option (Grid 12) := box27970_0_gram12_run0Rows.map Grid.ofRows
private theorem box27970_0_gram12_run0_eq : (box27970_0_gram11_left.bind (run row27970Orientation.signs 2 0xb781b451)) = box27970_0_gram12_run0 := by decide +kernel

private theorem box27970_0_gram12_run : box27970_0_gram11_left.bind (run row27970Orientation.signs 2 0xb781b451) = box27970_0_gram12_run0 :=
  box27970_0_gram12_run0_eq

private def box27970_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram12_run0 0 0 3 11 (-132702028681120) false).map Grid.toRows)
private def box27970_0_gram12_left : Option (Grid 12) := box27970_0_gram12_leftRows.map Grid.ofRows
private theorem box27970_0_gram12_left_eq : splitChild? row27970Orientation.signs box27970_0_gram12_run0 0 0 3 11 (-132702028681120) false = box27970_0_gram12_left := by decide +kernel

private def box27970_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram12_run0 0 0 3 11 (-132702028681120) true).map Grid.toRows)
private def box27970_0_gram12_right : Option (Grid 12) := box27970_0_gram12_rightRows.map Grid.ofRows
private theorem box27970_0_gram12_right_eq : splitChild? row27970Orientation.signs box27970_0_gram12_run0 0 0 3 11 (-132702028681120) true = box27970_0_gram12_right := by decide +kernel

private def box27970_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram12_left.bind (run row27970Orientation.signs 8 0xb08361b3809363b996b873b891b898b3))).map Grid.toRows)
private def box27970_0_gram13_run0 : Option (Grid 12) := box27970_0_gram13_run0Rows.map Grid.ofRows
private theorem box27970_0_gram13_run0_eq : (box27970_0_gram12_left.bind (run row27970Orientation.signs 8 0xb08361b3809363b996b873b891b898b3)) = box27970_0_gram13_run0 := by decide +kernel

private theorem box27970_0_gram13_run : box27970_0_gram12_left.bind (run row27970Orientation.signs 8 0xb08361b3809363b996b873b891b898b3) = box27970_0_gram13_run0 :=
  box27970_0_gram13_run0_eq

private def box27970_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram13_run0 0 0 1 11 (25519093134631) false).map Grid.toRows)
private def box27970_0_gram13_left : Option (Grid 12) := box27970_0_gram13_leftRows.map Grid.ofRows
private theorem box27970_0_gram13_left_eq : splitChild? row27970Orientation.signs box27970_0_gram13_run0 0 0 1 11 (25519093134631) false = box27970_0_gram13_left := by decide +kernel

private def box27970_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram13_run0 0 0 1 11 (25519093134631) true).map Grid.toRows)
private def box27970_0_gram13_right : Option (Grid 12) := box27970_0_gram13_rightRows.map Grid.ofRows
private theorem box27970_0_gram13_right_eq : splitChild? row27970Orientation.signs box27970_0_gram13_run0 0 0 1 11 (25519093134631) true = box27970_0_gram13_right := by decide +kernel

private def box27970_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram13_left.bind (run row27970Orientation.signs 14 0xa0b6ba74a753607276b175b170b1b781a09571b461b481b3b451b031))).map Grid.toRows)
private def box27970_0_gram14_run0 : Option (Grid 12) := box27970_0_gram14_run0Rows.map Grid.ofRows
private theorem box27970_0_gram14_run0_eq : (box27970_0_gram13_left.bind (run row27970Orientation.signs 14 0xa0b6ba74a753607276b175b170b1b781a09571b461b481b3b451b031)) = box27970_0_gram14_run0 := by decide +kernel

private theorem box27970_0_gram14_run : box27970_0_gram13_left.bind (run row27970Orientation.signs 14 0xa0b6ba74a753607276b175b170b1b781a09571b461b481b3b451b031) = box27970_0_gram14_run0 :=
  box27970_0_gram14_run0_eq

def box27970_0_gram14 : Tree 12 := .close 14 0xa0b6ba74a753607276b175b170b1b781a09571b461b481b3b451b031
private theorem box27970_0_gram14_checked : box27970_0_gram14.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box27970_0_gram14_run (by decide +kernel)

private def box27970_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram13_right.bind (run row27970Orientation.signs 26 0xb06464a36372607276b164b173b143b13270a3b973b843b8619871b461b470b4ba7491b361b3a75375b184b140b1b781b451b031))).map Grid.toRows)
private def box27970_0_gram15_run0 : Option (Grid 12) := box27970_0_gram15_run0Rows.map Grid.ofRows
private theorem box27970_0_gram15_run0_eq : (box27970_0_gram13_right.bind (run row27970Orientation.signs 26 0xb06464a36372607276b164b173b143b13270a3b973b843b8619871b461b470b4ba7491b361b3a75375b184b140b1b781b451b031)) = box27970_0_gram15_run0 := by decide +kernel

private theorem box27970_0_gram15_run : box27970_0_gram13_right.bind (run row27970Orientation.signs 26 0xb06464a36372607276b164b173b143b13270a3b973b843b8619871b461b470b4ba7491b361b3a75375b184b140b1b781b451b031) = box27970_0_gram15_run0 :=
  box27970_0_gram15_run0_eq

def box27970_0_gram15 : Tree 12 := .close 26 0xb06464a36372607276b164b173b143b13270a3b973b843b8619871b461b470b4ba7491b361b3a75375b184b140b1b781b451b031
private theorem box27970_0_gram15_checked : box27970_0_gram15.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box27970_0_gram15_run (by decide +kernel)

def box27970_0_gram13 : Tree 12 := .split 8 0xb08361b3809363b996b873b891b898b3 1 11 (25519093134631) box27970_0_gram14 box27970_0_gram15
private theorem box27970_0_gram13_checked : box27970_0_gram13.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box27970_0_gram13_run box27970_0_gram13_left_eq box27970_0_gram13_right_eq box27970_0_gram14_checked box27970_0_gram15_checked

private def box27970_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram12_right.bind (run row27970Orientation.signs 32 0x60a96098a0b6809690869683607263b1768161b0a043607243b180b170b1b7817681438161b0a095819384b1b03191b861b88193b08391b3809363b991b898b3ba93))).map Grid.toRows)
private def box27970_0_gram16_run0 : Option (Grid 12) := box27970_0_gram16_run0Rows.map Grid.ofRows
private theorem box27970_0_gram16_run0_eq : (box27970_0_gram12_right.bind (run row27970Orientation.signs 32 0x60a96098a0b6809690869683607263b1768161b0a043607243b180b170b1b7817681438161b0a095819384b1b03191b861b88193b08391b3809363b991b898b3ba93)) = box27970_0_gram16_run0 := by decide +kernel

private def box27970_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram16_run0.bind (run row27970Orientation.signs 1 0x60a9))).map Grid.toRows)
private def box27970_0_gram16_run32 : Option (Grid 12) := box27970_0_gram16_run32Rows.map Grid.ofRows
private theorem box27970_0_gram16_run32_eq : (box27970_0_gram16_run0.bind (run row27970Orientation.signs 1 0x60a9)) = box27970_0_gram16_run32 := by decide +kernel

private theorem box27970_0_gram16_run : box27970_0_gram12_right.bind (run row27970Orientation.signs 33 0x60a96098a0b6809690869683607263b1768161b0a043607243b180b170b1b7817681438161b0a095819384b1b03191b861b88193b08391b3809363b991b898b3ba93) = box27970_0_gram16_run32 :=
  run_from_eq row27970Orientation.signs 32 1 0x60a96098a0b6809690869683607263b1768161b0a043607243b180b170b1b7817681438161b0a095819384b1b03191b861b88193b08391b3809363b991b898b3ba93 box27970_0_gram16_run0_eq (box27970_0_gram16_run32_eq)

def box27970_0_gram16 : Tree 12 := .close 33 0x60a96098a0b6809690869683607263b1768161b0a043607243b180b170b1b7817681438161b0a095819384b1b03191b861b88193b08391b3809363b991b898b3ba93
private theorem box27970_0_gram16_checked : box27970_0_gram16.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box27970_0_gram16_run (by decide +kernel)

def box27970_0_gram12 : Tree 12 := .split 2 0xb781b451 3 11 (-132702028681120) box27970_0_gram13 box27970_0_gram16
private theorem box27970_0_gram12_checked : box27970_0_gram12.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box27970_0_gram12_run box27970_0_gram12_left_eq box27970_0_gram12_right_eq box27970_0_gram13_checked box27970_0_gram16_checked

private def box27970_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram11_right.bind (run row27970Orientation.signs 19 0x71b4b78171b4b78171b4b78171b4b78171b4b78171b4b78143b871b461b484b1b781b451b051))).map Grid.toRows)
private def box27970_0_gram17_run0 : Option (Grid 12) := box27970_0_gram17_run0Rows.map Grid.ofRows
private theorem box27970_0_gram17_run0_eq : (box27970_0_gram11_right.bind (run row27970Orientation.signs 19 0x71b4b78171b4b78171b4b78171b4b78171b4b78171b4b78143b871b461b484b1b781b451b051)) = box27970_0_gram17_run0 := by decide +kernel

private theorem box27970_0_gram17_run : box27970_0_gram11_right.bind (run row27970Orientation.signs 19 0x71b4b78171b4b78171b4b78171b4b78171b4b78171b4b78143b871b461b484b1b781b451b051) = box27970_0_gram17_run0 :=
  box27970_0_gram17_run0_eq

private def box27970_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram17_run0 0 0 3 11 (-132702028681120) false).map Grid.toRows)
private def box27970_0_gram17_left : Option (Grid 12) := box27970_0_gram17_leftRows.map Grid.ofRows
private theorem box27970_0_gram17_left_eq : splitChild? row27970Orientation.signs box27970_0_gram17_run0 0 0 3 11 (-132702028681120) false = box27970_0_gram17_left := by decide +kernel

private def box27970_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram17_run0 0 0 3 11 (-132702028681120) true).map Grid.toRows)
private def box27970_0_gram17_right : Option (Grid 12) := box27970_0_gram17_rightRows.map Grid.ofRows
private theorem box27970_0_gram17_right_eq : splitChild? row27970Orientation.signs box27970_0_gram17_run0 0 0 3 11 (-132702028681120) true = box27970_0_gram17_right := by decide +kernel

private def box27970_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram17_left.bind (run row27970Orientation.signs 32 0xa2b6ba83a281a871b27182712130a3b932a6ba74a1b3a253a78163baa3b963b952b696a5ba74a874a7b3a1b365a3ba93a893a3b963b9ba74a7b3ba93a3b9ba74a7b3ba93a3b9ba74a753a3b9ba74a753b781a3b9ba74a753754173b863b471b498b343b1b781))).map Grid.toRows)
private def box27970_0_gram18_run0 : Option (Grid 12) := box27970_0_gram18_run0Rows.map Grid.ofRows
private theorem box27970_0_gram18_run0_eq : (box27970_0_gram17_left.bind (run row27970Orientation.signs 32 0xa2b6ba83a281a871b27182712130a3b932a6ba74a1b3a253a78163baa3b963b952b696a5ba74a874a7b3a1b365a3ba93a893a3b963b9ba74a7b3ba93a3b9ba74a7b3ba93a3b9ba74a753a3b9ba74a753b781a3b9ba74a753754173b863b471b498b343b1b781)) = box27970_0_gram18_run0 := by decide +kernel

private def box27970_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram18_run0.bind (run row27970Orientation.signs 19 0xa2b6ba83a281a871b27182712130a3b932a6ba74a1b3a253a78163baa3b963b952b696a5ba74))).map Grid.toRows)
private def box27970_0_gram18_run32 : Option (Grid 12) := box27970_0_gram18_run32Rows.map Grid.ofRows
private theorem box27970_0_gram18_run32_eq : (box27970_0_gram18_run0.bind (run row27970Orientation.signs 19 0xa2b6ba83a281a871b27182712130a3b932a6ba74a1b3a253a78163baa3b963b952b696a5ba74)) = box27970_0_gram18_run32 := by decide +kernel

private theorem box27970_0_gram18_run : box27970_0_gram17_left.bind (run row27970Orientation.signs 51 0xa2b6ba83a281a871b27182712130a3b932a6ba74a1b3a253a78163baa3b963b952b696a5ba74a874a7b3a1b365a3ba93a893a3b963b9ba74a7b3ba93a3b9ba74a7b3ba93a3b9ba74a753a3b9ba74a753b781a3b9ba74a753754173b863b471b498b343b1b781) = box27970_0_gram18_run32 :=
  run_from_eq row27970Orientation.signs 32 19 0xa2b6ba83a281a871b27182712130a3b932a6ba74a1b3a253a78163baa3b963b952b696a5ba74a874a7b3a1b365a3ba93a893a3b963b9ba74a7b3ba93a3b9ba74a7b3ba93a3b9ba74a753a3b9ba74a753b781a3b9ba74a753754173b863b471b498b343b1b781 box27970_0_gram18_run0_eq (box27970_0_gram18_run32_eq)

def box27970_0_gram18 : Tree 12 := .close 51 0xa2b6ba83a281a871b27182712130a3b932a6ba74a1b3a253a78163baa3b963b952b696a5ba74a874a7b3a1b365a3ba93a893a3b963b9ba74a7b3ba93a3b9ba74a7b3ba93a3b9ba74a753a3b9ba74a753b781a3b9ba74a753754173b863b471b498b343b1b781
private theorem box27970_0_gram18_checked : box27970_0_gram18.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box27970_0_gram18_run (by decide +kernel)

private def box27970_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram17_right.bind (run row27970Orientation.signs 6 0x61b363b996b494b3b04343b1))).map Grid.toRows)
private def box27970_0_gram19_run0 : Option (Grid 12) := box27970_0_gram19_run0Rows.map Grid.ofRows
private theorem box27970_0_gram19_run0_eq : (box27970_0_gram17_right.bind (run row27970Orientation.signs 6 0x61b363b996b494b3b04343b1)) = box27970_0_gram19_run0 := by decide +kernel

private theorem box27970_0_gram19_run : box27970_0_gram17_right.bind (run row27970Orientation.signs 6 0x61b363b996b494b3b04343b1) = box27970_0_gram19_run0 :=
  box27970_0_gram19_run0_eq

private def box27970_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram19_run0 0 0 1 11 (49337523256073) false).map Grid.toRows)
private def box27970_0_gram19_left : Option (Grid 12) := box27970_0_gram19_leftRows.map Grid.ofRows
private theorem box27970_0_gram19_left_eq : splitChild? row27970Orientation.signs box27970_0_gram19_run0 0 0 1 11 (49337523256073) false = box27970_0_gram19_left := by decide +kernel

private def box27970_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram19_run0 0 0 1 11 (49337523256073) true).map Grid.toRows)
private def box27970_0_gram19_right : Option (Grid 12) := box27970_0_gram19_rightRows.map Grid.ofRows
private theorem box27970_0_gram19_right_eq : splitChild? row27970Orientation.signs box27970_0_gram19_run0 0 0 1 11 (49337523256073) true = box27970_0_gram19_right := by decide +kernel

private def box27970_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram19_left.bind (run row27970Orientation.signs 11 0x40a9a0b6ba43607276b143b170b140b1b781b451b031))).map Grid.toRows)
private def box27970_0_gram20_run0 : Option (Grid 12) := box27970_0_gram20_run0Rows.map Grid.ofRows
private theorem box27970_0_gram20_run0_eq : (box27970_0_gram19_left.bind (run row27970Orientation.signs 11 0x40a9a0b6ba43607276b143b170b140b1b781b451b031)) = box27970_0_gram20_run0 := by decide +kernel

private theorem box27970_0_gram20_run : box27970_0_gram19_left.bind (run row27970Orientation.signs 11 0x40a9a0b6ba43607276b143b170b140b1b781b451b031) = box27970_0_gram20_run0 :=
  box27970_0_gram20_run0_eq

def box27970_0_gram20 : Tree 12 := .close 11 0x40a9a0b6ba43607276b143b170b140b1b781b451b031
private theorem box27970_0_gram20_checked : box27970_0_gram20.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box27970_0_gram20_run (by decide +kernel)

private def box27970_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram19_right.bind (run row27970Orientation.signs 12 0x431040a9a0b694b3ba43607276b143b170b140b1b451b031))).map Grid.toRows)
private def box27970_0_gram21_run0 : Option (Grid 12) := box27970_0_gram21_run0Rows.map Grid.ofRows
private theorem box27970_0_gram21_run0_eq : (box27970_0_gram19_right.bind (run row27970Orientation.signs 12 0x431040a9a0b694b3ba43607276b143b170b140b1b451b031)) = box27970_0_gram21_run0 := by decide +kernel

private theorem box27970_0_gram21_run : box27970_0_gram19_right.bind (run row27970Orientation.signs 12 0x431040a9a0b694b3ba43607276b143b170b140b1b451b031) = box27970_0_gram21_run0 :=
  box27970_0_gram21_run0_eq

def box27970_0_gram21 : Tree 12 := .close 12 0x431040a9a0b694b3ba43607276b143b170b140b1b451b031
private theorem box27970_0_gram21_checked : box27970_0_gram21.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box27970_0_gram21_run (by decide +kernel)

def box27970_0_gram19 : Tree 12 := .split 6 0x61b363b996b494b3b04343b1 1 11 (49337523256073) box27970_0_gram20 box27970_0_gram21
private theorem box27970_0_gram19_checked : box27970_0_gram19.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box27970_0_gram19_run box27970_0_gram19_left_eq box27970_0_gram19_right_eq box27970_0_gram20_checked box27970_0_gram21_checked

def box27970_0_gram17 : Tree 12 := .split 19 0x71b4b78171b4b78171b4b78171b4b78171b4b78171b4b78143b871b461b484b1b781b451b051 3 11 (-132702028681120) box27970_0_gram18 box27970_0_gram19
private theorem box27970_0_gram17_checked : box27970_0_gram17.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box27970_0_gram17_run box27970_0_gram17_left_eq box27970_0_gram17_right_eq box27970_0_gram18_checked box27970_0_gram19_checked

def box27970_0_gram11 : Tree 12 := .split 0 0x0 1 11 (37428308195352) box27970_0_gram12 box27970_0_gram17
private theorem box27970_0_gram11_checked : box27970_0_gram11.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box27970_0_gram11_run box27970_0_gram11_left_eq box27970_0_gram11_right_eq box27970_0_gram12_checked box27970_0_gram17_checked

def box27970_0_gram3 : Tree 12 := .split 0 0x0 3 11 (-156520458802562) box27970_0_gram4 box27970_0_gram11
private theorem box27970_0_gram3_checked : box27970_0_gram3.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box27970_0_gram3_run box27970_0_gram3_left_eq box27970_0_gram3_right_eq box27970_0_gram4_checked box27970_0_gram11_checked

private def box27970_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram2_right.bind (run row27970Orientation.signs 8 0x43b8b34143b8b34175b484b1b781b451))).map Grid.toRows)
private def box27970_0_gram22_run0 : Option (Grid 12) := box27970_0_gram22_run0Rows.map Grid.ofRows
private theorem box27970_0_gram22_run0_eq : (box27970_0_gram2_right.bind (run row27970Orientation.signs 8 0x43b8b34143b8b34175b484b1b781b451)) = box27970_0_gram22_run0 := by decide +kernel

private theorem box27970_0_gram22_run : box27970_0_gram2_right.bind (run row27970Orientation.signs 8 0x43b8b34143b8b34175b484b1b781b451) = box27970_0_gram22_run0 :=
  box27970_0_gram22_run0_eq

private def box27970_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram22_run0 0 0 3 11 (-140689318053083) false).map Grid.toRows)
private def box27970_0_gram22_left : Option (Grid 12) := box27970_0_gram22_leftRows.map Grid.ofRows
private theorem box27970_0_gram22_left_eq : splitChild? row27970Orientation.signs box27970_0_gram22_run0 0 0 3 11 (-140689318053083) false = box27970_0_gram22_left := by decide +kernel

private def box27970_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram22_run0 0 0 3 11 (-140689318053083) true).map Grid.toRows)
private def box27970_0_gram22_right : Option (Grid 12) := box27970_0_gram22_rightRows.map Grid.ofRows
private theorem box27970_0_gram22_right_eq : splitChild? row27970Orientation.signs box27970_0_gram22_run0 0 0 3 11 (-140689318053083) true = box27970_0_gram22_right := by decide +kernel

private def box27970_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram22_left.bind (run row27970Orientation.signs 32 0x82a1a891a281a87198718271213032a663b497a498b3a1b39183a253a8b143b1a891a7919781b341534194b03250a3b963b943b852b696b497a4ba7498b3a1b391b365a3527375b184b150b1b781b451b3415341b03194b0a3b963b973b843b896b463b4ba748193b1839183b08384b143b1a791b7819781b451b341b031403194b043b897a498b391b3ba93a893b193a19381939183b083a75384b143b18091b451b341b03194b097b873b843b898b391b3b183b341b031))).map Grid.toRows)
private def box27970_0_gram23_run0 : Option (Grid 12) := box27970_0_gram23_run0Rows.map Grid.ofRows
private theorem box27970_0_gram23_run0_eq : (box27970_0_gram22_left.bind (run row27970Orientation.signs 32 0x82a1a891a281a87198718271213032a663b497a498b3a1b39183a253a8b143b1a891a7919781b341534194b03250a3b963b943b852b696b497a4ba7498b3a1b391b365a3527375b184b150b1b781b451b3415341b03194b0a3b963b973b843b896b463b4ba748193b1839183b08384b143b1a791b7819781b451b341b031403194b043b897a498b391b3ba93a893b193a19381939183b083a75384b143b18091b451b341b03194b097b873b843b898b391b3b183b341b031)) = box27970_0_gram23_run0 := by decide +kernel

private def box27970_0_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram23_run0.bind (run row27970Orientation.signs 32 0x82a1a891a281a87198718271213032a663b497a498b3a1b39183a253a8b143b1a891a7919781b341534194b03250a3b963b943b852b696b497a4ba7498b3a1b391b365a3527375b184b150b1b781b451b3415341b03194b0a3b963b973b843b896b463b4ba748193b1839183b08384b143b1a791b7819781))).map Grid.toRows)
private def box27970_0_gram23_run32 : Option (Grid 12) := box27970_0_gram23_run32Rows.map Grid.ofRows
private theorem box27970_0_gram23_run32_eq : (box27970_0_gram23_run0.bind (run row27970Orientation.signs 32 0x82a1a891a281a87198718271213032a663b497a498b3a1b39183a253a8b143b1a891a7919781b341534194b03250a3b963b943b852b696b497a4ba7498b3a1b391b365a3527375b184b150b1b781b451b3415341b03194b0a3b963b973b843b896b463b4ba748193b1839183b08384b143b1a791b7819781)) = box27970_0_gram23_run32 := by decide +kernel

private def box27970_0_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram23_run32.bind (run row27970Orientation.signs 28 0x82a1a891a281a87198718271213032a663b497a498b3a1b39183a253a8b143b1a891a7919781b341534194b03250a3b963b943b852b696b4))).map Grid.toRows)
private def box27970_0_gram23_run64 : Option (Grid 12) := box27970_0_gram23_run64Rows.map Grid.ofRows
private theorem box27970_0_gram23_run64_eq : (box27970_0_gram23_run32.bind (run row27970Orientation.signs 28 0x82a1a891a281a87198718271213032a663b497a498b3a1b39183a253a8b143b1a891a7919781b341534194b03250a3b963b943b852b696b4)) = box27970_0_gram23_run64 := by decide +kernel

private theorem box27970_0_gram23_run : box27970_0_gram22_left.bind (run row27970Orientation.signs 92 0x82a1a891a281a87198718271213032a663b497a498b3a1b39183a253a8b143b1a891a7919781b341534194b03250a3b963b943b852b696b497a4ba7498b3a1b391b365a3527375b184b150b1b781b451b3415341b03194b0a3b963b973b843b896b463b4ba748193b1839183b08384b143b1a791b7819781b451b341b031403194b043b897a498b391b3ba93a893b193a19381939183b083a75384b143b18091b451b341b03194b097b873b843b898b391b3b183b341b031) = box27970_0_gram23_run64 :=
  run_from_eq row27970Orientation.signs 32 60 0x82a1a891a281a87198718271213032a663b497a498b3a1b39183a253a8b143b1a891a7919781b341534194b03250a3b963b943b852b696b497a4ba7498b3a1b391b365a3527375b184b150b1b781b451b3415341b03194b0a3b963b973b843b896b463b4ba748193b1839183b08384b143b1a791b7819781b451b341b031403194b043b897a498b391b3ba93a893b193a19381939183b083a75384b143b18091b451b341b03194b097b873b843b898b391b3b183b341b031 box27970_0_gram23_run0_eq (run_from_eq row27970Orientation.signs 32 28 0x82a1a891a281a87198718271213032a663b497a498b3a1b39183a253a8b143b1a891a7919781b341534194b03250a3b963b943b852b696b497a4ba7498b3a1b391b365a3527375b184b150b1b781b451b3415341b03194b0a3b963b973b843b896b463b4ba748193b1839183b08384b143b1a791b7819781 box27970_0_gram23_run32_eq (box27970_0_gram23_run64_eq))

def box27970_0_gram23 : Tree 12 := .close 92 0x82a1a891a281a87198718271213032a663b497a498b3a1b39183a253a8b143b1a891a7919781b341534194b03250a3b963b943b852b696b497a4ba7498b3a1b391b365a3527375b184b150b1b781b451b3415341b03194b0a3b963b973b843b896b463b4ba748193b1839183b08384b143b1a791b7819781b451b341b031403194b043b897a498b391b3ba93a893b193a19381939183b083a75384b143b18091b451b341b03194b097b873b843b898b391b3b183b341b031
private theorem box27970_0_gram23_checked : box27970_0_gram23.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box27970_0_gram23_run (by decide +kernel)

private def box27970_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram22_right.bind (run row27970Orientation.signs 2 0xa89398b3))).map Grid.toRows)
private def box27970_0_gram24_run0 : Option (Grid 12) := box27970_0_gram24_run0Rows.map Grid.ofRows
private theorem box27970_0_gram24_run0_eq : (box27970_0_gram22_right.bind (run row27970Orientation.signs 2 0xa89398b3)) = box27970_0_gram24_run0 := by decide +kernel

private theorem box27970_0_gram24_run : box27970_0_gram22_right.bind (run row27970Orientation.signs 2 0xa89398b3) = box27970_0_gram24_run0 :=
  box27970_0_gram24_run0_eq

private def box27970_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram24_run0 0 0 1 11 (85065168438236) false).map Grid.toRows)
private def box27970_0_gram24_left : Option (Grid 12) := box27970_0_gram24_leftRows.map Grid.ofRows
private theorem box27970_0_gram24_left_eq : splitChild? row27970Orientation.signs box27970_0_gram24_run0 0 0 1 11 (85065168438236) false = box27970_0_gram24_left := by decide +kernel

private def box27970_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram24_run0 0 0 1 11 (85065168438236) true).map Grid.toRows)
private def box27970_0_gram24_right : Option (Grid 12) := box27970_0_gram24_rightRows.map Grid.ofRows
private theorem box27970_0_gram24_right_eq : splitChild? row27970Orientation.signs box27970_0_gram24_run0 0 0 1 11 (85065168438236) true = box27970_0_gram24_right := by decide +kernel

private def box27970_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram24_left.bind (run row27970Orientation.signs 5 0xb78163b471b443b1b451))).map Grid.toRows)
private def box27970_0_gram25_run0 : Option (Grid 12) := box27970_0_gram25_run0Rows.map Grid.ofRows
private theorem box27970_0_gram25_run0_eq : (box27970_0_gram24_left.bind (run row27970Orientation.signs 5 0xb78163b471b443b1b451)) = box27970_0_gram25_run0 := by decide +kernel

private theorem box27970_0_gram25_run : box27970_0_gram24_left.bind (run row27970Orientation.signs 5 0xb78163b471b443b1b451) = box27970_0_gram25_run0 :=
  box27970_0_gram25_run0_eq

private def box27970_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram25_run0 0 0 3 11 (-124786458306381) false).map Grid.toRows)
private def box27970_0_gram25_left : Option (Grid 12) := box27970_0_gram25_leftRows.map Grid.ofRows
private theorem box27970_0_gram25_left_eq : splitChild? row27970Orientation.signs box27970_0_gram25_run0 0 0 3 11 (-124786458306381) false = box27970_0_gram25_left := by decide +kernel

private def box27970_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram25_run0 0 0 3 11 (-124786458306381) true).map Grid.toRows)
private def box27970_0_gram25_right : Option (Grid 12) := box27970_0_gram25_rightRows.map Grid.ofRows
private theorem box27970_0_gram25_right_eq : splitChild? row27970Orientation.signs box27970_0_gram25_run0 0 0 3 11 (-124786458306381) true = box27970_0_gram25_right := by decide +kernel

private def box27970_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram25_left.bind (run row27970Orientation.signs 32 0x321032b9219892b6b2a6ba74a253a7919281b271827152b02130a3b952b6b2a632a6ba74a1b365a3a25350b1a7919781a1b0a3b952b697a4ba74b0835273a753a05375b150b18091b781a3b963b96598ba7485938193968392839183b083a753534194b063b997b873b843b863b480b498b391b343b1b031))).map Grid.toRows)
private def box27970_0_gram26_run0 : Option (Grid 12) := box27970_0_gram26_run0Rows.map Grid.ofRows
private theorem box27970_0_gram26_run0_eq : (box27970_0_gram25_left.bind (run row27970Orientation.signs 32 0x321032b9219892b6b2a6ba74a253a7919281b271827152b02130a3b952b6b2a632a6ba74a1b365a3a25350b1a7919781a1b0a3b952b697a4ba74b0835273a753a05375b150b18091b781a3b963b96598ba7485938193968392839183b083a753534194b063b997b873b843b863b480b498b391b343b1b031)) = box27970_0_gram26_run0 := by decide +kernel

private def box27970_0_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram26_run0.bind (run row27970Orientation.signs 28 0x321032b9219892b6b2a6ba74a253a7919281b271827152b02130a3b952b6b2a632a6ba74a1b365a3a25350b1a7919781a1b0a3b952b697a4))).map Grid.toRows)
private def box27970_0_gram26_run32 : Option (Grid 12) := box27970_0_gram26_run32Rows.map Grid.ofRows
private theorem box27970_0_gram26_run32_eq : (box27970_0_gram26_run0.bind (run row27970Orientation.signs 28 0x321032b9219892b6b2a6ba74a253a7919281b271827152b02130a3b952b6b2a632a6ba74a1b365a3a25350b1a7919781a1b0a3b952b697a4)) = box27970_0_gram26_run32 := by decide +kernel

private theorem box27970_0_gram26_run : box27970_0_gram25_left.bind (run row27970Orientation.signs 60 0x321032b9219892b6b2a6ba74a253a7919281b271827152b02130a3b952b6b2a632a6ba74a1b365a3a25350b1a7919781a1b0a3b952b697a4ba74b0835273a753a05375b150b18091b781a3b963b96598ba7485938193968392839183b083a753534194b063b997b873b843b863b480b498b391b343b1b031) = box27970_0_gram26_run32 :=
  run_from_eq row27970Orientation.signs 32 28 0x321032b9219892b6b2a6ba74a253a7919281b271827152b02130a3b952b6b2a632a6ba74a1b365a3a25350b1a7919781a1b0a3b952b697a4ba74b0835273a753a05375b150b18091b781a3b963b96598ba7485938193968392839183b083a753534194b063b997b873b843b863b480b498b391b343b1b031 box27970_0_gram26_run0_eq (box27970_0_gram26_run32_eq)

def box27970_0_gram26 : Tree 12 := .close 60 0x321032b9219892b6b2a6ba74a253a7919281b271827152b02130a3b952b6b2a632a6ba74a1b365a3a25350b1a7919781a1b0a3b952b697a4ba74b0835273a753a05375b150b18091b781a3b963b96598ba7485938193968392839183b083a753534194b063b997b873b843b863b480b498b391b343b1b031
private theorem box27970_0_gram26_checked : box27970_0_gram26.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box27970_0_gram26_run (by decide +kernel)

private def box27970_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram25_right.bind (run row27970Orientation.signs 10 0x61b3b08363b985939683809163b943b898b391b3))).map Grid.toRows)
private def box27970_0_gram27_run0 : Option (Grid 12) := box27970_0_gram27_run0Rows.map Grid.ofRows
private theorem box27970_0_gram27_run0_eq : (box27970_0_gram25_right.bind (run row27970Orientation.signs 10 0x61b3b08363b985939683809163b943b898b391b3)) = box27970_0_gram27_run0 := by decide +kernel

private theorem box27970_0_gram27_run : box27970_0_gram25_right.bind (run row27970Orientation.signs 10 0x61b3b08363b985939683809163b943b898b391b3) = box27970_0_gram27_run0 :=
  box27970_0_gram27_run0_eq

private def box27970_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram27_run0 0 0 1 11 (73155953377515) false).map Grid.toRows)
private def box27970_0_gram27_left : Option (Grid 12) := box27970_0_gram27_leftRows.map Grid.ofRows
private theorem box27970_0_gram27_left_eq : splitChild? row27970Orientation.signs box27970_0_gram27_run0 0 0 1 11 (73155953377515) false = box27970_0_gram27_left := by decide +kernel

private def box27970_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram27_run0 0 0 1 11 (73155953377515) true).map Grid.toRows)
private def box27970_0_gram27_right : Option (Grid 12) := box27970_0_gram27_rightRows.map Grid.ofRows
private theorem box27970_0_gram27_right_eq : splitChild? row27970Orientation.signs box27970_0_gram27_run0 0 0 1 11 (73155953377515) true = box27970_0_gram27_right := by decide +kernel

private def box27970_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram27_left.bind (run row27970Orientation.signs 32 0xb0a6ba74ba93a0536053607276b165b170b160b1b781a781534161b0a740a8b9a3b963b9a0b6a895a09596b494b381b3ba43a143607243b170b150b1b781b451b031))).map Grid.toRows)
private def box27970_0_gram28_run0 : Option (Grid 12) := box27970_0_gram28_run0Rows.map Grid.ofRows
private theorem box27970_0_gram28_run0_eq : (box27970_0_gram27_left.bind (run row27970Orientation.signs 32 0xb0a6ba74ba93a0536053607276b165b170b160b1b781a781534161b0a740a8b9a3b963b9a0b6a895a09596b494b381b3ba43a143607243b170b150b1b781b451b031)) = box27970_0_gram28_run0 := by decide +kernel

private def box27970_0_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram28_run0.bind (run row27970Orientation.signs 1 0xb0a6))).map Grid.toRows)
private def box27970_0_gram28_run32 : Option (Grid 12) := box27970_0_gram28_run32Rows.map Grid.ofRows
private theorem box27970_0_gram28_run32_eq : (box27970_0_gram28_run0.bind (run row27970Orientation.signs 1 0xb0a6)) = box27970_0_gram28_run32 := by decide +kernel

private theorem box27970_0_gram28_run : box27970_0_gram27_left.bind (run row27970Orientation.signs 33 0xb0a6ba74ba93a0536053607276b165b170b160b1b781a781534161b0a740a8b9a3b963b9a0b6a895a09596b494b381b3ba43a143607243b170b150b1b781b451b031) = box27970_0_gram28_run32 :=
  run_from_eq row27970Orientation.signs 32 1 0xb0a6ba74ba93a0536053607276b165b170b160b1b781a781534161b0a740a8b9a3b963b9a0b6a895a09596b494b381b3ba43a143607243b170b150b1b781b451b031 box27970_0_gram28_run0_eq (box27970_0_gram28_run32_eq)

def box27970_0_gram28 : Tree 12 := .close 33 0xb0a6ba74ba93a0536053607276b165b170b160b1b781a781534161b0a740a8b9a3b963b9a0b6a895a09596b494b381b3ba43a143607243b170b150b1b781b451b031
private theorem box27970_0_gram28_checked : box27970_0_gram28.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram27_left = true :=
  Tree.checkToFrom_close_eq box27970_0_gram28_run (by decide +kernel)

private def box27970_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram27_right.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a5a295527452b142b197819281827152b02130b2a692a632a697a4ba74a25350b1a78194b052b0a3b963b952b6b2a6a184ba74a1b365a396839283b0839083a753a2535341a8b9a3b973b843b8a89563b480b45274ba5475b184b143b152b150b1b781b451b031))).map Grid.toRows)
private def box27970_0_gram29_run0 : Option (Grid 12) := box27970_0_gram29_run0Rows.map Grid.ofRows
private theorem box27970_0_gram29_run0_eq : (box27970_0_gram27_right.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a5a295527452b142b197819281827152b02130b2a692a632a697a4ba74a25350b1a78194b052b0a3b963b952b6b2a6a184ba74a1b365a396839283b0839083a753a2535341a8b9a3b973b843b8a89563b480b45274ba5475b184b143b152b150b1b781b451b031)) = box27970_0_gram29_run0 := by decide +kernel

private def box27970_0_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram29_run0.bind (run row27970Orientation.signs 24 0x321032b92197b2a692a5a295527452b142b197819281827152b02130b2a692a632a697a4ba74a25350b1a78194b052b0))).map Grid.toRows)
private def box27970_0_gram29_run32 : Option (Grid 12) := box27970_0_gram29_run32Rows.map Grid.ofRows
private theorem box27970_0_gram29_run32_eq : (box27970_0_gram29_run0.bind (run row27970Orientation.signs 24 0x321032b92197b2a692a5a295527452b142b197819281827152b02130b2a692a632a697a4ba74a25350b1a78194b052b0)) = box27970_0_gram29_run32 := by decide +kernel

private theorem box27970_0_gram29_run : box27970_0_gram27_right.bind (run row27970Orientation.signs 56 0x321032b92197b2a692a5a295527452b142b197819281827152b02130b2a692a632a697a4ba74a25350b1a78194b052b0a3b963b952b6b2a6a184ba74a1b365a396839283b0839083a753a2535341a8b9a3b973b843b8a89563b480b45274ba5475b184b143b152b150b1b781b451b031) = box27970_0_gram29_run32 :=
  run_from_eq row27970Orientation.signs 32 24 0x321032b92197b2a692a5a295527452b142b197819281827152b02130b2a692a632a697a4ba74a25350b1a78194b052b0a3b963b952b6b2a6a184ba74a1b365a396839283b0839083a753a2535341a8b9a3b973b843b8a89563b480b45274ba5475b184b143b152b150b1b781b451b031 box27970_0_gram29_run0_eq (box27970_0_gram29_run32_eq)

def box27970_0_gram29 : Tree 12 := .close 56 0x321032b92197b2a692a5a295527452b142b197819281827152b02130b2a692a632a697a4ba74a25350b1a78194b052b0a3b963b952b6b2a6a184ba74a1b365a396839283b0839083a753a2535341a8b9a3b973b843b8a89563b480b45274ba5475b184b143b152b150b1b781b451b031
private theorem box27970_0_gram29_checked : box27970_0_gram29.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram27_right = true :=
  Tree.checkToFrom_close_eq box27970_0_gram29_run (by decide +kernel)

def box27970_0_gram27 : Tree 12 := .split 10 0x61b3b08363b985939683809163b943b898b391b3 1 11 (73155953377515) box27970_0_gram28 box27970_0_gram29
private theorem box27970_0_gram27_checked : box27970_0_gram27.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram25_right = true :=
  Tree.checkToFrom_split_eq box27970_0_gram27_run box27970_0_gram27_left_eq box27970_0_gram27_right_eq box27970_0_gram28_checked box27970_0_gram29_checked

def box27970_0_gram25 : Tree 12 := .split 5 0xb78163b471b443b1b451 3 11 (-124786458306381) box27970_0_gram26 box27970_0_gram27
private theorem box27970_0_gram25_checked : box27970_0_gram25.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box27970_0_gram25_run box27970_0_gram25_left_eq box27970_0_gram25_right_eq box27970_0_gram26_checked box27970_0_gram27_checked

private def box27970_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram24_right.bind (run row27970Orientation.signs 32 0x321032b9219792a5a25352b19281827152b0213092b792b652b6b2a632a663b4ba74b15465a3a753a25343b150b19781b451b741a3b963b952b696b497a4ba74b15465a3b0835273a753b451b74175415341b03194b063b973b843b8a39596b463b471b480b4b15484b143b1b781b4515341b031403194b043b871b4b15491b375b143b1b781b451b051b031))).map Grid.toRows)
private def box27970_0_gram30_run0 : Option (Grid 12) := box27970_0_gram30_run0Rows.map Grid.ofRows
private theorem box27970_0_gram30_run0_eq : (box27970_0_gram24_right.bind (run row27970Orientation.signs 32 0x321032b9219792a5a25352b19281827152b0213092b792b652b6b2a632a663b4ba74b15465a3a753a25343b150b19781b451b741a3b963b952b696b497a4ba74b15465a3b0835273a753b451b74175415341b03194b063b973b843b8a39596b463b471b480b4b15484b143b1b781b4515341b031403194b043b871b4b15491b375b143b1b781b451b051b031)) = box27970_0_gram30_run0 := by decide +kernel

private def box27970_0_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram30_run0.bind (run row27970Orientation.signs 32 0x321032b9219792a5a25352b19281827152b0213092b792b652b6b2a632a663b4ba74b15465a3a753a25343b150b19781b451b741a3b963b952b696b497a4ba74b15465a3b0835273a753b451))).map Grid.toRows)
private def box27970_0_gram30_run32 : Option (Grid 12) := box27970_0_gram30_run32Rows.map Grid.ofRows
private theorem box27970_0_gram30_run32_eq : (box27970_0_gram30_run0.bind (run row27970Orientation.signs 32 0x321032b9219792a5a25352b19281827152b0213092b792b652b6b2a632a663b4ba74b15465a3a753a25343b150b19781b451b741a3b963b952b696b497a4ba74b15465a3b0835273a753b451)) = box27970_0_gram30_run32 := by decide +kernel

private def box27970_0_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram30_run32.bind (run row27970Orientation.signs 6 0x321032b9219792a5a25352b1))).map Grid.toRows)
private def box27970_0_gram30_run64 : Option (Grid 12) := box27970_0_gram30_run64Rows.map Grid.ofRows
private theorem box27970_0_gram30_run64_eq : (box27970_0_gram30_run32.bind (run row27970Orientation.signs 6 0x321032b9219792a5a25352b1)) = box27970_0_gram30_run64 := by decide +kernel

private theorem box27970_0_gram30_run : box27970_0_gram24_right.bind (run row27970Orientation.signs 70 0x321032b9219792a5a25352b19281827152b0213092b792b652b6b2a632a663b4ba74b15465a3a753a25343b150b19781b451b741a3b963b952b696b497a4ba74b15465a3b0835273a753b451b74175415341b03194b063b973b843b8a39596b463b471b480b4b15484b143b1b781b4515341b031403194b043b871b4b15491b375b143b1b781b451b051b031) = box27970_0_gram30_run64 :=
  run_from_eq row27970Orientation.signs 32 38 0x321032b9219792a5a25352b19281827152b0213092b792b652b6b2a632a663b4ba74b15465a3a753a25343b150b19781b451b741a3b963b952b696b497a4ba74b15465a3b0835273a753b451b74175415341b03194b063b973b843b8a39596b463b471b480b4b15484b143b1b781b4515341b031403194b043b871b4b15491b375b143b1b781b451b051b031 box27970_0_gram30_run0_eq (run_from_eq row27970Orientation.signs 32 6 0x321032b9219792a5a25352b19281827152b0213092b792b652b6b2a632a663b4ba74b15465a3a753a25343b150b19781b451b741a3b963b952b696b497a4ba74b15465a3b0835273a753b451 box27970_0_gram30_run32_eq (box27970_0_gram30_run64_eq))

def box27970_0_gram30 : Tree 12 := .close 70 0x321032b9219792a5a25352b19281827152b0213092b792b652b6b2a632a663b4ba74b15465a3a753a25343b150b19781b451b741a3b963b952b696b497a4ba74b15465a3b0835273a753b451b74175415341b03194b063b973b843b8a39596b463b471b480b4b15484b143b1b781b4515341b031403194b043b871b4b15491b375b143b1b781b451b051b031
private theorem box27970_0_gram30_checked : box27970_0_gram30.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box27970_0_gram30_run (by decide +kernel)

def box27970_0_gram24 : Tree 12 := .split 2 0xa89398b3 1 11 (85065168438236) box27970_0_gram25 box27970_0_gram30
private theorem box27970_0_gram24_checked : box27970_0_gram24.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram22_right = true :=
  Tree.checkToFrom_split_eq box27970_0_gram24_run box27970_0_gram24_left_eq box27970_0_gram24_right_eq box27970_0_gram25_checked box27970_0_gram30_checked

def box27970_0_gram22 : Tree 12 := .split 8 0x43b8b34143b8b34175b484b1b781b451 3 11 (-140689318053083) box27970_0_gram23 box27970_0_gram24
private theorem box27970_0_gram22_checked : box27970_0_gram22.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27970_0_gram22_run box27970_0_gram22_left_eq box27970_0_gram22_right_eq box27970_0_gram23_checked box27970_0_gram24_checked

def box27970_0_gram2 : Tree 12 := .split 0 0x0 1 11 (61246738316794) box27970_0_gram3 box27970_0_gram22
theorem box27970_0_gram2_checked : box27970_0_gram2.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27970_0_gram2_run box27970_0_gram2_left_eq box27970_0_gram2_right_eq box27970_0_gram3_checked box27970_0_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
