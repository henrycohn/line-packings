module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.Bounds

/-! # Gram checks for row 27970 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram2_left.bind (run row27970Orientation.signs 1 0x63a9))).map Grid.toRows)
private def box27970_6_gram3_run0 : Option (Grid 12) := box27970_6_gram3_run0Rows.map Grid.ofRows
private theorem box27970_6_gram3_run0_eq : (box27970_6_gram2_left.bind (run row27970Orientation.signs 1 0x63a9)) = box27970_6_gram3_run0 := by decide +kernel

private theorem box27970_6_gram3_run : box27970_6_gram2_left.bind (run row27970Orientation.signs 1 0x63a9) = box27970_6_gram3_run0 :=
  box27970_6_gram3_run0_eq

private def box27970_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram3_run0 0 0 1 11 (47212717115687) false).map Grid.toRows)
private def box27970_6_gram3_left : Option (Grid 12) := box27970_6_gram3_leftRows.map Grid.ofRows
private theorem box27970_6_gram3_left_eq : splitChild? row27970Orientation.signs box27970_6_gram3_run0 0 0 1 11 (47212717115687) false = box27970_6_gram3_left := by decide +kernel

private def box27970_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram3_run0 0 0 1 11 (47212717115687) true).map Grid.toRows)
private def box27970_6_gram3_right : Option (Grid 12) := box27970_6_gram3_rightRows.map Grid.ofRows
private theorem box27970_6_gram3_right_eq : splitChild? row27970Orientation.signs box27970_6_gram3_run0 0 0 1 11 (47212717115687) true = box27970_6_gram3_right := by decide +kernel

private def box27970_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram3_left.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_6_gram4_run0 : Option (Grid 12) := box27970_6_gram4_run0Rows.map Grid.ofRows
private theorem box27970_6_gram4_run0_eq : (box27970_6_gram3_left.bind (run row27970Orientation.signs 1 0xb031)) = box27970_6_gram4_run0 := by decide +kernel

private theorem box27970_6_gram4_run : box27970_6_gram3_left.bind (run row27970Orientation.signs 1 0xb031) = box27970_6_gram4_run0 :=
  box27970_6_gram4_run0_eq

private def box27970_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram4_run0 0 0 3 11 (-183085206186910) false).map Grid.toRows)
private def box27970_6_gram4_left : Option (Grid 12) := box27970_6_gram4_leftRows.map Grid.ofRows
private theorem box27970_6_gram4_left_eq : splitChild? row27970Orientation.signs box27970_6_gram4_run0 0 0 3 11 (-183085206186910) false = box27970_6_gram4_left := by decide +kernel

private def box27970_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram4_run0 0 0 3 11 (-183085206186910) true).map Grid.toRows)
private def box27970_6_gram4_right : Option (Grid 12) := box27970_6_gram4_rightRows.map Grid.ofRows
private theorem box27970_6_gram4_right_eq : splitChild? row27970Orientation.signs box27970_6_gram4_run0 0 0 3 11 (-183085206186910) true = box27970_6_gram4_right := by decide +kernel

private def box27970_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram4_left.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_6_gram5_run0 : Option (Grid 12) := box27970_6_gram5_run0Rows.map Grid.ofRows
private theorem box27970_6_gram5_run0_eq : (box27970_6_gram4_left.bind (run row27970Orientation.signs 1 0xb031)) = box27970_6_gram5_run0 := by decide +kernel

private theorem box27970_6_gram5_run : box27970_6_gram4_left.bind (run row27970Orientation.signs 1 0xb031) = box27970_6_gram5_run0 :=
  box27970_6_gram5_run0_eq

def box27970_6_gram5 : Tree 12 := .close 1 0xb031
private theorem box27970_6_gram5_checked : box27970_6_gram5.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box27970_6_gram5_run (by decide +kernel)

private def box27970_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram4_right.bind (run row27970Orientation.signs 13 0xb08380b1b08380b1b08380b1b08361988093918398b391b361b3))).map Grid.toRows)
private def box27970_6_gram6_run0 : Option (Grid 12) := box27970_6_gram6_run0Rows.map Grid.ofRows
private theorem box27970_6_gram6_run0_eq : (box27970_6_gram4_right.bind (run row27970Orientation.signs 13 0xb08380b1b08380b1b08380b1b08361988093918398b391b361b3)) = box27970_6_gram6_run0 := by decide +kernel

private theorem box27970_6_gram6_run : box27970_6_gram4_right.bind (run row27970Orientation.signs 13 0xb08380b1b08380b1b08380b1b08361988093918398b391b361b3) = box27970_6_gram6_run0 :=
  box27970_6_gram6_run0_eq

private def box27970_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram6_run0 0 0 1 11 (33638412600832) false).map Grid.toRows)
private def box27970_6_gram6_left : Option (Grid 12) := box27970_6_gram6_leftRows.map Grid.ofRows
private theorem box27970_6_gram6_left_eq : splitChild? row27970Orientation.signs box27970_6_gram6_run0 0 0 1 11 (33638412600832) false = box27970_6_gram6_left := by decide +kernel

private def box27970_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram6_run0 0 0 1 11 (33638412600832) true).map Grid.toRows)
private def box27970_6_gram6_right : Option (Grid 12) := box27970_6_gram6_rightRows.map Grid.ofRows
private theorem box27970_6_gram6_right_eq : splitChild? row27970Orientation.signs box27970_6_gram6_run0 0 0 1 11 (33638412600832) true = box27970_6_gram6_right := by decide +kernel

private def box27970_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram6_left.bind (run row27970Orientation.signs 32 0x706276b1603161b06130631063b961b360836072706276b161b096406072706276b170b1b78161b063b960b971b4607276b170b1b78194b0964071b461b4607276b164b170b140b1b78194b063b471b461b4b08364b180b1b781b451b031))).map Grid.toRows)
private def box27970_6_gram7_run0 : Option (Grid 12) := box27970_6_gram7_run0Rows.map Grid.ofRows
private theorem box27970_6_gram7_run0_eq : (box27970_6_gram6_left.bind (run row27970Orientation.signs 32 0x706276b1603161b06130631063b961b360836072706276b161b096406072706276b170b1b78161b063b960b971b4607276b170b1b78194b0964071b461b4607276b164b170b140b1b78194b063b471b461b4b08364b180b1b781b451b031)) = box27970_6_gram7_run0 := by decide +kernel

private def box27970_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram7_run0.bind (run row27970Orientation.signs 15 0x706276b1603161b06130631063b961b360836072706276b161b096406072))).map Grid.toRows)
private def box27970_6_gram7_run32 : Option (Grid 12) := box27970_6_gram7_run32Rows.map Grid.ofRows
private theorem box27970_6_gram7_run32_eq : (box27970_6_gram7_run0.bind (run row27970Orientation.signs 15 0x706276b1603161b06130631063b961b360836072706276b161b096406072)) = box27970_6_gram7_run32 := by decide +kernel

private theorem box27970_6_gram7_run : box27970_6_gram6_left.bind (run row27970Orientation.signs 47 0x706276b1603161b06130631063b961b360836072706276b161b096406072706276b170b1b78161b063b960b971b4607276b170b1b78194b0964071b461b4607276b164b170b140b1b78194b063b471b461b4b08364b180b1b781b451b031) = box27970_6_gram7_run32 :=
  run_from_eq row27970Orientation.signs 32 15 0x706276b1603161b06130631063b961b360836072706276b161b096406072706276b170b1b78161b063b960b971b4607276b170b1b78194b0964071b461b4607276b164b170b140b1b78194b063b471b461b4b08364b180b1b781b451b031 box27970_6_gram7_run0_eq (box27970_6_gram7_run32_eq)

def box27970_6_gram7 : Tree 12 := .close 47 0x706276b1603161b06130631063b961b360836072706276b161b096406072706276b170b1b78161b063b960b971b4607276b170b1b78194b0964071b461b4607276b164b170b140b1b78194b063b471b461b4b08364b180b1b781b451b031
private theorem box27970_6_gram7_checked : box27970_6_gram7.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box27970_6_gram7_run (by decide +kernel)

private def box27970_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram6_right.bind (run row27970Orientation.signs 29 0xba31a130a3b9a0b9a0b6ba74ba53a7539053607276b175b150b1b78173b86198a39571b461b470b491b3b08364b153b180b140b1b781b451b031))).map Grid.toRows)
private def box27970_6_gram8_run0 : Option (Grid 12) := box27970_6_gram8_run0Rows.map Grid.ofRows
private theorem box27970_6_gram8_run0_eq : (box27970_6_gram6_right.bind (run row27970Orientation.signs 29 0xba31a130a3b9a0b9a0b6ba74ba53a7539053607276b175b150b1b78173b86198a39571b461b470b491b3b08364b153b180b140b1b781b451b031)) = box27970_6_gram8_run0 := by decide +kernel

private theorem box27970_6_gram8_run : box27970_6_gram6_right.bind (run row27970Orientation.signs 29 0xba31a130a3b9a0b9a0b6ba74ba53a7539053607276b175b150b1b78173b86198a39571b461b470b491b3b08364b153b180b140b1b781b451b031) = box27970_6_gram8_run0 :=
  box27970_6_gram8_run0_eq

def box27970_6_gram8 : Tree 12 := .close 29 0xba31a130a3b9a0b9a0b6ba74ba53a7539053607276b175b150b1b78173b86198a39571b461b470b491b3b08364b153b180b140b1b781b451b031
private theorem box27970_6_gram8_checked : box27970_6_gram8.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box27970_6_gram8_run (by decide +kernel)

def box27970_6_gram6 : Tree 12 := .split 13 0xb08380b1b08380b1b08380b1b08361988093918398b391b361b3 1 11 (33638412600832) box27970_6_gram7 box27970_6_gram8
private theorem box27970_6_gram6_checked : box27970_6_gram6.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27970_6_gram6_run box27970_6_gram6_left_eq box27970_6_gram6_right_eq box27970_6_gram7_checked box27970_6_gram8_checked

def box27970_6_gram4 : Tree 12 := .split 1 0xb031 3 11 (-183085206186910) box27970_6_gram5 box27970_6_gram6
private theorem box27970_6_gram4_checked : box27970_6_gram4.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box27970_6_gram4_run box27970_6_gram4_left_eq box27970_6_gram4_right_eq box27970_6_gram5_checked box27970_6_gram6_checked

private def box27970_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram3_right.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_6_gram9_run0 : Option (Grid 12) := box27970_6_gram9_run0Rows.map Grid.ofRows
private theorem box27970_6_gram9_run0_eq : (box27970_6_gram3_right.bind (run row27970Orientation.signs 1 0xb031)) = box27970_6_gram9_run0 := by decide +kernel

private theorem box27970_6_gram9_run : box27970_6_gram3_right.bind (run row27970Orientation.signs 1 0xb031) = box27970_6_gram9_run0 :=
  box27970_6_gram9_run0_eq

def box27970_6_gram9 : Tree 12 := .close 1 0xb031
private theorem box27970_6_gram9_checked : box27970_6_gram9.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box27970_6_gram9_run (by decide +kernel)

def box27970_6_gram3 : Tree 12 := .split 1 0x63a9 1 11 (47212717115687) box27970_6_gram4 box27970_6_gram9
theorem box27970_6_gram3_checked : box27970_6_gram3.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box27970_6_gram3_run box27970_6_gram3_left_eq box27970_6_gram3_right_eq box27970_6_gram4_checked box27970_6_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
