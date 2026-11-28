module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27789 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27789_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27789Pattern row27789Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27789_15_start : Option (Grid 12) := box27789_15_startRows.map Grid.ofRows
private theorem box27789_15_start_eq : (some (angleStart row27789Pattern row27789Cuts (209329421742506, 209698857649439))) = box27789_15_start := by decide +kernel

private def box27789_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_15_start.bind (run row27789Orientation.signs 20 0xa395a1b481b497a4b184618498a395a3ba53a95364b953a9a95384b1b48161b8a39581b4b384b184))).map Grid.toRows)
private def box27789_15_gram0_run0 : Option (Grid 12) := box27789_15_gram0_run0Rows.map Grid.ofRows
private theorem box27789_15_gram0_run0_eq : (box27789_15_start.bind (run row27789Orientation.signs 20 0xa395a1b481b497a4b184618498a395a3ba53a95364b953a9a95384b1b48161b8a39581b4b384b184)) = box27789_15_gram0_run0 := by decide +kernel

private theorem box27789_15_gram0_run : box27789_15_start.bind (run row27789Orientation.signs 20 0xa395a1b481b497a4b184618498a395a3ba53a95364b953a9a95384b1b48161b8a39581b4b384b184) = box27789_15_gram0_run0 :=
  box27789_15_gram0_run0_eq

private def box27789_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_15_gram0_run0 0 0 1 10 (116848201624706) false).map Grid.toRows)
private def box27789_15_gram0_left : Option (Grid 12) := box27789_15_gram0_leftRows.map Grid.ofRows
private theorem box27789_15_gram0_left_eq : splitChild? row27789Orientation.signs box27789_15_gram0_run0 0 0 1 10 (116848201624706) false = box27789_15_gram0_left := by decide +kernel

private def box27789_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_15_gram0_run0 0 0 1 10 (116848201624706) true).map Grid.toRows)
private def box27789_15_gram0_right : Option (Grid 12) := box27789_15_gram0_rightRows.map Grid.ofRows
private theorem box27789_15_gram0_right_eq : splitChild? row27789Orientation.signs box27789_15_gram0_run0 0 0 1 10 (116848201624706) true = box27789_15_gram0_right := by decide +kernel

private def box27789_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_15_gram0_left.bind (run row27789Orientation.signs 23 0x10636072706276b1b7a1709163b961b9b3a8619898a5b3a5b1a591a5a19585b4b7a491a471a4859354a1ba51ba41))).map Grid.toRows)
private def box27789_15_gram1_run0 : Option (Grid 12) := box27789_15_gram1_run0Rows.map Grid.ofRows
private theorem box27789_15_gram1_run0_eq : (box27789_15_gram0_left.bind (run row27789Orientation.signs 23 0x10636072706276b1b7a1709163b961b9b3a8619898a5b3a5b1a591a5a19585b4b7a491a471a4859354a1ba51ba41)) = box27789_15_gram1_run0 := by decide +kernel

private theorem box27789_15_gram1_run : box27789_15_gram0_left.bind (run row27789Orientation.signs 23 0x10636072706276b1b7a1709163b961b9b3a8619898a5b3a5b1a591a5a19585b4b7a491a471a4859354a1ba51ba41) = box27789_15_gram1_run0 :=
  box27789_15_gram1_run0_eq

def box27789_15_gram1 : Tree 12 := .close 23 0x10636072706276b1b7a1709163b961b9b3a8619898a5b3a5b1a591a5a19585b4b7a491a471a4859354a1ba51ba41
private theorem box27789_15_gram1_checked : box27789_15_gram1.checkToFrom row27789Orientation.signs (fun _ => false) box27789_15_gram0_left = true :=
  Tree.checkToFrom_close_eq box27789_15_gram1_run (by decide +kernel)

private def box27789_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_15_gram0_right.bind (run row27789Orientation.signs 32 0x43b891a5439571a4a1935471b34143b891a571a4a193b34143b891a5a193b34143b891a5a193b34143b891a5a193b34143b891a5a193b34143b891a5a19391a5a193b34143b891a5a193b341a6b9b3a943b891a591a3a193ba81b341))).map Grid.toRows)
private def box27789_15_gram2_run0 : Option (Grid 12) := box27789_15_gram2_run0Rows.map Grid.ofRows
private theorem box27789_15_gram2_run0_eq : (box27789_15_gram0_right.bind (run row27789Orientation.signs 32 0x43b891a5439571a4a1935471b34143b891a571a4a193b34143b891a5a193b34143b891a5a193b34143b891a5a193b34143b891a5a193b34143b891a5a19391a5a193b34143b891a5a193b341a6b9b3a943b891a591a3a193ba81b341)) = box27789_15_gram2_run0 := by decide +kernel

private def box27789_15_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_15_gram2_run0.bind (run row27789Orientation.signs 14 0x43b891a5439571a4a1935471b34143b891a571a4a193b34143b891a5))).map Grid.toRows)
private def box27789_15_gram2_run32 : Option (Grid 12) := box27789_15_gram2_run32Rows.map Grid.ofRows
private theorem box27789_15_gram2_run32_eq : (box27789_15_gram2_run0.bind (run row27789Orientation.signs 14 0x43b891a5439571a4a1935471b34143b891a571a4a193b34143b891a5)) = box27789_15_gram2_run32 := by decide +kernel

private theorem box27789_15_gram2_run : box27789_15_gram0_right.bind (run row27789Orientation.signs 46 0x43b891a5439571a4a1935471b34143b891a571a4a193b34143b891a5a193b34143b891a5a193b34143b891a5a193b34143b891a5a193b34143b891a5a19391a5a193b34143b891a5a193b341a6b9b3a943b891a591a3a193ba81b341) = box27789_15_gram2_run32 :=
  run_from_eq row27789Orientation.signs 32 14 0x43b891a5439571a4a1935471b34143b891a571a4a193b34143b891a5a193b34143b891a5a193b34143b891a5a193b34143b891a5a193b34143b891a5a19391a5a193b34143b891a5a193b341a6b9b3a943b891a591a3a193ba81b341 box27789_15_gram2_run0_eq (box27789_15_gram2_run32_eq)

private def box27789_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_15_gram2_run32 0 0 1 10 (142323321072001) false).map Grid.toRows)
private def box27789_15_gram2_left : Option (Grid 12) := box27789_15_gram2_leftRows.map Grid.ofRows
private theorem box27789_15_gram2_left_eq : splitChild? row27789Orientation.signs box27789_15_gram2_run32 0 0 1 10 (142323321072001) false = box27789_15_gram2_left := by decide +kernel

private def box27789_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_15_gram2_run32 0 0 1 10 (142323321072001) true).map Grid.toRows)
private def box27789_15_gram2_right : Option (Grid 12) := box27789_15_gram2_rightRows.map Grid.ofRows
private theorem box27789_15_gram2_right_eq : splitChild? row27789Orientation.signs box27789_15_gram2_run32 0 0 1 10 (142323321072001) true = box27789_15_gram2_right := by decide +kernel

private def box27789_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_15_gram2_left.bind (run row27789Orientation.signs 32 0x60a3a673607276b1b761762063b961a973957094b384a6b360a3607276b197a173a1a091b751b7419031403163b961b961a943b8b3a591a5439571a47094a6b3a69397a154a1ba41a0314031))).map Grid.toRows)
private def box27789_15_gram3_run0 : Option (Grid 12) := box27789_15_gram3_run0Rows.map Grid.ofRows
private theorem box27789_15_gram3_run0_eq : (box27789_15_gram2_left.bind (run row27789Orientation.signs 32 0x60a3a673607276b1b761762063b961a973957094b384a6b360a3607276b197a173a1a091b751b7419031403163b961b961a943b8b3a591a5439571a47094a6b3a69397a154a1ba41a0314031)) = box27789_15_gram3_run0 := by decide +kernel

private def box27789_15_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_15_gram3_run0.bind (run row27789Orientation.signs 6 0x60a3a673607276b1b7617620))).map Grid.toRows)
private def box27789_15_gram3_run32 : Option (Grid 12) := box27789_15_gram3_run32Rows.map Grid.ofRows
private theorem box27789_15_gram3_run32_eq : (box27789_15_gram3_run0.bind (run row27789Orientation.signs 6 0x60a3a673607276b1b7617620)) = box27789_15_gram3_run32 := by decide +kernel

private theorem box27789_15_gram3_run : box27789_15_gram2_left.bind (run row27789Orientation.signs 38 0x60a3a673607276b1b761762063b961a973957094b384a6b360a3607276b197a173a1a091b751b7419031403163b961b961a943b8b3a591a5439571a47094a6b3a69397a154a1ba41a0314031) = box27789_15_gram3_run32 :=
  run_from_eq row27789Orientation.signs 32 6 0x60a3a673607276b1b761762063b961a973957094b384a6b360a3607276b197a173a1a091b751b7419031403163b961b961a943b8b3a591a5439571a47094a6b3a69397a154a1ba41a0314031 box27789_15_gram3_run0_eq (box27789_15_gram3_run32_eq)

def box27789_15_gram3 : Tree 12 := .close 38 0x60a3a673607276b1b761762063b961a973957094b384a6b360a3607276b197a173a1a091b751b7419031403163b961b961a943b8b3a591a5439571a47094a6b3a69397a154a1ba41a0314031
private theorem box27789_15_gram3_checked : box27789_15_gram3.checkToFrom row27789Orientation.signs (fun _ => false) box27789_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box27789_15_gram3_run (by decide +kernel)

private def box27789_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_15_gram2_right.bind (run row27789Orientation.signs 22 0x8063607276b180b170b1b091b741b031903163b961b9b3a9b7a8b1a591a571a491a3ba93a19387a1ba81b341))).map Grid.toRows)
private def box27789_15_gram4_run0 : Option (Grid 12) := box27789_15_gram4_run0Rows.map Grid.ofRows
private theorem box27789_15_gram4_run0_eq : (box27789_15_gram2_right.bind (run row27789Orientation.signs 22 0x8063607276b180b170b1b091b741b031903163b961b9b3a9b7a8b1a591a571a491a3ba93a19387a1ba81b341)) = box27789_15_gram4_run0 := by decide +kernel

private theorem box27789_15_gram4_run : box27789_15_gram2_right.bind (run row27789Orientation.signs 22 0x8063607276b180b170b1b091b741b031903163b961b9b3a9b7a8b1a591a571a491a3ba93a19387a1ba81b341) = box27789_15_gram4_run0 :=
  box27789_15_gram4_run0_eq

def box27789_15_gram4 : Tree 12 := .close 22 0x8063607276b180b170b1b091b741b031903163b961b9b3a9b7a8b1a591a571a491a3ba93a19387a1ba81b341
private theorem box27789_15_gram4_checked : box27789_15_gram4.checkToFrom row27789Orientation.signs (fun _ => false) box27789_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box27789_15_gram4_run (by decide +kernel)

def box27789_15_gram2 : Tree 12 := .split 46 0x43b891a5439571a4a1935471b34143b891a571a4a193b34143b891a5a193b34143b891a5a193b34143b891a5a193b34143b891a5a193b34143b891a5a19391a5a193b34143b891a5a193b341a6b9b3a943b891a591a3a193ba81b341 1 10 (142323321072001) box27789_15_gram3 box27789_15_gram4
private theorem box27789_15_gram2_checked : box27789_15_gram2.checkToFrom row27789Orientation.signs (fun _ => false) box27789_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27789_15_gram2_run box27789_15_gram2_left_eq box27789_15_gram2_right_eq box27789_15_gram3_checked box27789_15_gram4_checked

def box27789_15_gram0 : Tree 12 := .split 20 0xa395a1b481b497a4b184618498a395a3ba53a95364b953a9a95384b1b48161b8a39581b4b384b184 1 10 (116848201624706) box27789_15_gram1 box27789_15_gram2
private theorem box27789_15_gram0_checked : box27789_15_gram0.checkToFrom row27789Orientation.signs (fun _ => false) box27789_15_start = true :=
  Tree.checkToFrom_split_eq box27789_15_gram0_run box27789_15_gram0_left_eq box27789_15_gram0_right_eq box27789_15_gram1_checked box27789_15_gram2_checked

def box27789_15 : CoherenceTree 12 := .box box27789_15_gram0

theorem box27789_15_checked : box27789_15.withAngles row27789Pattern row27789Orientation.signs row27789Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27789Pattern) (s := row27789Orientation.signs) (cuts := row27789Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27789_15_gram0)
    box27789_15_start_eq box27789_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
