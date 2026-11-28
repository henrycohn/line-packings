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
private def box27970_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram1_right.bind (run row27970Orientation.signs 1 0xb093))).map Grid.toRows)
private def box27970_1_gram33_run0 : Option (Grid 12) := box27970_1_gram33_run0Rows.map Grid.ofRows
private theorem box27970_1_gram33_run0_eq : (box27970_1_gram1_right.bind (run row27970Orientation.signs 1 0xb093)) = box27970_1_gram33_run0 := by decide +kernel

private theorem box27970_1_gram33_run : box27970_1_gram1_right.bind (run row27970Orientation.signs 1 0xb093) = box27970_1_gram33_run0 :=
  box27970_1_gram33_run0_eq

private def box27970_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram33_run0 0 0 3 11 (-62142239410325) false).map Grid.toRows)
private def box27970_1_gram33_left : Option (Grid 12) := box27970_1_gram33_leftRows.map Grid.ofRows
private theorem box27970_1_gram33_left_eq : splitChild? row27970Orientation.signs box27970_1_gram33_run0 0 0 3 11 (-62142239410325) false = box27970_1_gram33_left := by decide +kernel

private def box27970_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram33_run0 0 0 3 11 (-62142239410325) true).map Grid.toRows)
private def box27970_1_gram33_right : Option (Grid 12) := box27970_1_gram33_rightRows.map Grid.ofRows
private theorem box27970_1_gram33_right_eq : splitChild? row27970Orientation.signs box27970_1_gram33_run0 0 0 3 11 (-62142239410325) true = box27970_1_gram33_right := by decide +kernel

private theorem box27970_1_gram34_run : box27970_1_gram33_left.bind (run row27970Orientation.signs 0 0x0) = box27970_1_gram33_left :=
  run_from_zero row27970Orientation.signs 0 box27970_1_gram33_left

private def box27970_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram33_left 0 0 1 11 (62142239410324) false).map Grid.toRows)
private def box27970_1_gram34_left : Option (Grid 12) := box27970_1_gram34_leftRows.map Grid.ofRows
private theorem box27970_1_gram34_left_eq : splitChild? row27970Orientation.signs box27970_1_gram33_left 0 0 1 11 (62142239410324) false = box27970_1_gram34_left := by decide +kernel

private def box27970_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram33_left 0 0 1 11 (62142239410324) true).map Grid.toRows)
private def box27970_1_gram34_right : Option (Grid 12) := box27970_1_gram34_rightRows.map Grid.ofRows
private theorem box27970_1_gram34_right_eq : splitChild? row27970Orientation.signs box27970_1_gram33_left 0 0 1 11 (62142239410324) true = box27970_1_gram34_right := by decide +kernel

private theorem box27970_1_gram35_run : box27970_1_gram34_left.bind (run row27970Orientation.signs 0 0x0) = box27970_1_gram34_left :=
  run_from_zero row27970Orientation.signs 0 box27970_1_gram34_left

private def box27970_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram34_left 0 0 3 11 (-85872992000668) false).map Grid.toRows)
private def box27970_1_gram35_left : Option (Grid 12) := box27970_1_gram35_leftRows.map Grid.ofRows
private theorem box27970_1_gram35_left_eq : splitChild? row27970Orientation.signs box27970_1_gram34_left 0 0 3 11 (-85872992000668) false = box27970_1_gram35_left := by decide +kernel

private def box27970_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram34_left 0 0 3 11 (-85872992000668) true).map Grid.toRows)
private def box27970_1_gram35_right : Option (Grid 12) := box27970_1_gram35_rightRows.map Grid.ofRows
private theorem box27970_1_gram35_right_eq : splitChild? row27970Orientation.signs box27970_1_gram34_left 0 0 3 11 (-85872992000668) true = box27970_1_gram35_right := by decide +kernel

private def box27970_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram35_left.bind (run row27970Orientation.signs 6 0x61b8819391b391b898b3ba53))).map Grid.toRows)
private def box27970_1_gram36_run0 : Option (Grid 12) := box27970_1_gram36_run0Rows.map Grid.ofRows
private theorem box27970_1_gram36_run0_eq : (box27970_1_gram35_left.bind (run row27970Orientation.signs 6 0x61b8819391b391b898b3ba53)) = box27970_1_gram36_run0 := by decide +kernel

private theorem box27970_1_gram36_run : box27970_1_gram35_left.bind (run row27970Orientation.signs 6 0x61b8819391b391b898b3ba53) = box27970_1_gram36_run0 :=
  box27970_1_gram36_run0_eq

private def box27970_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram36_run0 0 0 1 11 (38411486819982) false).map Grid.toRows)
private def box27970_1_gram36_left : Option (Grid 12) := box27970_1_gram36_leftRows.map Grid.ofRows
private theorem box27970_1_gram36_left_eq : splitChild? row27970Orientation.signs box27970_1_gram36_run0 0 0 1 11 (38411486819982) false = box27970_1_gram36_left := by decide +kernel

private def box27970_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram36_run0 0 0 1 11 (38411486819982) true).map Grid.toRows)
private def box27970_1_gram36_right : Option (Grid 12) := box27970_1_gram36_rightRows.map Grid.ofRows
private theorem box27970_1_gram36_right_eq : splitChild? row27970Orientation.signs box27970_1_gram36_run0 0 0 1 11 (38411486819982) true = box27970_1_gram36_right := by decide +kernel

private def box27970_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram36_left.bind (run row27970Orientation.signs 26 0x60a9a0b69683a043607263b143b170b1b781768161b063b996b471b494b3b453607243b1768161b043b773b170b1b781b451b031))).map Grid.toRows)
private def box27970_1_gram37_run0 : Option (Grid 12) := box27970_1_gram37_run0Rows.map Grid.ofRows
private theorem box27970_1_gram37_run0_eq : (box27970_1_gram36_left.bind (run row27970Orientation.signs 26 0x60a9a0b69683a043607263b143b170b1b781768161b063b996b471b494b3b453607243b1768161b043b773b170b1b781b451b031)) = box27970_1_gram37_run0 := by decide +kernel

private theorem box27970_1_gram37_run : box27970_1_gram36_left.bind (run row27970Orientation.signs 26 0x60a9a0b69683a043607263b143b170b1b781768161b063b996b471b494b3b453607243b1768161b043b773b170b1b781b451b031) = box27970_1_gram37_run0 :=
  box27970_1_gram37_run0_eq

def box27970_1_gram37 : Tree 12 := .close 26 0x60a9a0b69683a043607263b143b170b1b781768161b063b996b471b494b3b453607243b1768161b043b773b170b1b781b451b031
private theorem box27970_1_gram37_checked : box27970_1_gram37.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram36_left = true :=
  Tree.checkToFrom_close_eq box27970_1_gram37_run (by decide +kernel)

private def box27970_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram36_right.bind (run row27970Orientation.signs 20 0xa4304310a3b940a9a0b6ba43607270b1b781768161b0a39571b494b353b143b140b1b781b451b031))).map Grid.toRows)
private def box27970_1_gram38_run0 : Option (Grid 12) := box27970_1_gram38_run0Rows.map Grid.ofRows
private theorem box27970_1_gram38_run0_eq : (box27970_1_gram36_right.bind (run row27970Orientation.signs 20 0xa4304310a3b940a9a0b6ba43607270b1b781768161b0a39571b494b353b143b140b1b781b451b031)) = box27970_1_gram38_run0 := by decide +kernel

private theorem box27970_1_gram38_run : box27970_1_gram36_right.bind (run row27970Orientation.signs 20 0xa4304310a3b940a9a0b6ba43607270b1b781768161b0a39571b494b353b143b140b1b781b451b031) = box27970_1_gram38_run0 :=
  box27970_1_gram38_run0_eq

def box27970_1_gram38 : Tree 12 := .close 20 0xa4304310a3b940a9a0b6ba43607270b1b781768161b0a39571b494b353b143b140b1b781b451b031
private theorem box27970_1_gram38_checked : box27970_1_gram38.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram36_right = true :=
  Tree.checkToFrom_close_eq box27970_1_gram38_run (by decide +kernel)

def box27970_1_gram36 : Tree 12 := .split 6 0x61b8819391b391b898b3ba53 1 11 (38411486819982) box27970_1_gram37 box27970_1_gram38
private theorem box27970_1_gram36_checked : box27970_1_gram36.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram35_left = true :=
  Tree.checkToFrom_split_eq box27970_1_gram36_run box27970_1_gram36_left_eq box27970_1_gram36_right_eq box27970_1_gram37_checked box27970_1_gram38_checked

private def box27970_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram35_right.bind (run row27970Orientation.signs 7 0xa2b64371b21098b3ba5373b1b031))).map Grid.toRows)
private def box27970_1_gram39_run0 : Option (Grid 12) := box27970_1_gram39_run0Rows.map Grid.ofRows
private theorem box27970_1_gram39_run0_eq : (box27970_1_gram35_right.bind (run row27970Orientation.signs 7 0xa2b64371b21098b3ba5373b1b031)) = box27970_1_gram39_run0 := by decide +kernel

private theorem box27970_1_gram39_run : box27970_1_gram35_right.bind (run row27970Orientation.signs 7 0xa2b64371b21098b3ba5373b1b031) = box27970_1_gram39_run0 :=
  box27970_1_gram39_run0_eq

private def box27970_1_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram39_run0 0 0 1 11 (38411486819982) false).map Grid.toRows)
private def box27970_1_gram39_left : Option (Grid 12) := box27970_1_gram39_leftRows.map Grid.ofRows
private theorem box27970_1_gram39_left_eq : splitChild? row27970Orientation.signs box27970_1_gram39_run0 0 0 1 11 (38411486819982) false = box27970_1_gram39_left := by decide +kernel

private def box27970_1_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram39_run0 0 0 1 11 (38411486819982) true).map Grid.toRows)
private def box27970_1_gram39_right : Option (Grid 12) := box27970_1_gram39_rightRows.map Grid.ofRows
private theorem box27970_1_gram39_right_eq : splitChild? row27970Orientation.signs box27970_1_gram39_run0 0 0 1 11 (38411486819982) true = box27970_1_gram39_right := by decide +kernel

private def box27970_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram39_left.bind (run row27970Orientation.signs 30 0x827182a02130a8b9a2b6a0b671b432a4ba43a043607243b170b1b7817681425161b021b0b210a2b671b452a3b45343b152b180b1b781b451b031b210))).map Grid.toRows)
private def box27970_1_gram40_run0 : Option (Grid 12) := box27970_1_gram40_run0Rows.map Grid.ofRows
private theorem box27970_1_gram40_run0_eq : (box27970_1_gram39_left.bind (run row27970Orientation.signs 30 0x827182a02130a8b9a2b6a0b671b432a4ba43a043607243b170b1b7817681425161b021b0b210a2b671b452a3b45343b152b180b1b781b451b031b210)) = box27970_1_gram40_run0 := by decide +kernel

private theorem box27970_1_gram40_run : box27970_1_gram39_left.bind (run row27970Orientation.signs 30 0x827182a02130a8b9a2b6a0b671b432a4ba43a043607243b170b1b7817681425161b021b0b210a2b671b452a3b45343b152b180b1b781b451b031b210) = box27970_1_gram40_run0 :=
  box27970_1_gram40_run0_eq

def box27970_1_gram40 : Tree 12 := .close 30 0x827182a02130a8b9a2b6a0b671b432a4ba43a043607243b170b1b7817681425161b021b0b210a2b671b452a3b45343b152b180b1b781b451b031b210
private theorem box27970_1_gram40_checked : box27970_1_gram40.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram39_left = true :=
  Tree.checkToFrom_close_eq box27970_1_gram40_run (by decide +kernel)

private def box27970_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram39_right.bind (run row27970Orientation.signs 12 0xb2a6b254a25452a342a35210a3b9a2b6ba4343b150b1b451))).map Grid.toRows)
private def box27970_1_gram41_run0 : Option (Grid 12) := box27970_1_gram41_run0Rows.map Grid.ofRows
private theorem box27970_1_gram41_run0_eq : (box27970_1_gram39_right.bind (run row27970Orientation.signs 12 0xb2a6b254a25452a342a35210a3b9a2b6ba4343b150b1b451)) = box27970_1_gram41_run0 := by decide +kernel

private theorem box27970_1_gram41_run : box27970_1_gram39_right.bind (run row27970Orientation.signs 12 0xb2a6b254a25452a342a35210a3b9a2b6ba4343b150b1b451) = box27970_1_gram41_run0 :=
  box27970_1_gram41_run0_eq

def box27970_1_gram41 : Tree 12 := .close 12 0xb2a6b254a25452a342a35210a3b9a2b6ba4343b150b1b451
private theorem box27970_1_gram41_checked : box27970_1_gram41.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram39_right = true :=
  Tree.checkToFrom_close_eq box27970_1_gram41_run (by decide +kernel)

def box27970_1_gram39 : Tree 12 := .split 7 0xa2b64371b21098b3ba5373b1b031 1 11 (38411486819982) box27970_1_gram40 box27970_1_gram41
private theorem box27970_1_gram39_checked : box27970_1_gram39.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram35_right = true :=
  Tree.checkToFrom_split_eq box27970_1_gram39_run box27970_1_gram39_left_eq box27970_1_gram39_right_eq box27970_1_gram40_checked box27970_1_gram41_checked

def box27970_1_gram35 : Tree 12 := .split 0 0x0 3 11 (-85872992000668) box27970_1_gram36 box27970_1_gram39
private theorem box27970_1_gram35_checked : box27970_1_gram35.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram34_left = true :=
  Tree.checkToFrom_split_eq box27970_1_gram35_run box27970_1_gram35_left_eq box27970_1_gram35_right_eq box27970_1_gram36_checked box27970_1_gram39_checked

private def box27970_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram34_right.bind (run row27970Orientation.signs 2 0x75b4b451))).map Grid.toRows)
private def box27970_1_gram42_run0 : Option (Grid 12) := box27970_1_gram42_run0Rows.map Grid.ofRows
private theorem box27970_1_gram42_run0_eq : (box27970_1_gram34_right.bind (run row27970Orientation.signs 2 0x75b4b451)) = box27970_1_gram42_run0 := by decide +kernel

private theorem box27970_1_gram42_run : box27970_1_gram34_right.bind (run row27970Orientation.signs 2 0x75b4b451) = box27970_1_gram42_run0 :=
  box27970_1_gram42_run0_eq

private def box27970_1_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram42_run0 0 0 1 11 (85872992000666) false).map Grid.toRows)
private def box27970_1_gram42_left : Option (Grid 12) := box27970_1_gram42_leftRows.map Grid.ofRows
private theorem box27970_1_gram42_left_eq : splitChild? row27970Orientation.signs box27970_1_gram42_run0 0 0 1 11 (85872992000666) false = box27970_1_gram42_left := by decide +kernel

private def box27970_1_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram42_run0 0 0 1 11 (85872992000666) true).map Grid.toRows)
private def box27970_1_gram42_right : Option (Grid 12) := box27970_1_gram42_rightRows.map Grid.ofRows
private theorem box27970_1_gram42_right_eq : splitChild? row27970Orientation.signs box27970_1_gram42_run0 0 0 1 11 (85872992000666) true = box27970_1_gram42_right := by decide +kernel

private def box27970_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram42_left.bind (run row27970Orientation.signs 7 0xb274b04375b143b1b78143b8b451))).map Grid.toRows)
private def box27970_1_gram43_run0 : Option (Grid 12) := box27970_1_gram43_run0Rows.map Grid.ofRows
private theorem box27970_1_gram43_run0_eq : (box27970_1_gram42_left.bind (run row27970Orientation.signs 7 0xb274b04375b143b1b78143b8b451)) = box27970_1_gram43_run0 := by decide +kernel

private theorem box27970_1_gram43_run : box27970_1_gram42_left.bind (run row27970Orientation.signs 7 0xb274b04375b143b1b78143b8b451) = box27970_1_gram43_run0 :=
  box27970_1_gram43_run0_eq

private def box27970_1_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram43_run0 0 0 3 11 (-85872992000668) false).map Grid.toRows)
private def box27970_1_gram43_left : Option (Grid 12) := box27970_1_gram43_leftRows.map Grid.ofRows
private theorem box27970_1_gram43_left_eq : splitChild? row27970Orientation.signs box27970_1_gram43_run0 0 0 3 11 (-85872992000668) false = box27970_1_gram43_left := by decide +kernel

private def box27970_1_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram43_run0 0 0 3 11 (-85872992000668) true).map Grid.toRows)
private def box27970_1_gram43_right : Option (Grid 12) := box27970_1_gram43_rightRows.map Grid.ofRows
private theorem box27970_1_gram43_right_eq : splitChild? row27970Orientation.signs box27970_1_gram43_run0 0 0 3 11 (-85872992000668) true = box27970_1_gram43_right := by decide +kernel

private def box27970_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram43_left.bind (run row27970Orientation.signs 2 0x73b898b3))).map Grid.toRows)
private def box27970_1_gram44_run0 : Option (Grid 12) := box27970_1_gram44_run0Rows.map Grid.ofRows
private theorem box27970_1_gram44_run0_eq : (box27970_1_gram43_left.bind (run row27970Orientation.signs 2 0x73b898b3)) = box27970_1_gram44_run0 := by decide +kernel

private theorem box27970_1_gram44_run : box27970_1_gram43_left.bind (run row27970Orientation.signs 2 0x73b898b3) = box27970_1_gram44_run0 :=
  box27970_1_gram44_run0_eq

private def box27970_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram44_run0 0 0 1 11 (74007615705495) false).map Grid.toRows)
private def box27970_1_gram44_left : Option (Grid 12) := box27970_1_gram44_leftRows.map Grid.ofRows
private theorem box27970_1_gram44_left_eq : splitChild? row27970Orientation.signs box27970_1_gram44_run0 0 0 1 11 (74007615705495) false = box27970_1_gram44_left := by decide +kernel

private def box27970_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram44_run0 0 0 1 11 (74007615705495) true).map Grid.toRows)
private def box27970_1_gram44_right : Option (Grid 12) := box27970_1_gram44_rightRows.map Grid.ofRows
private theorem box27970_1_gram44_right_eq : splitChild? row27970Orientation.signs box27970_1_gram44_run0 0 0 1 11 (74007615705495) true = box27970_1_gram44_right := by decide +kernel

private def box27970_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram44_left.bind (run row27970Orientation.signs 27 0xb0a660b565a3a0536372607276b170b1b781768161b0a3b963b961b8a0b696b473b471b494b381b3ba4353b143b150b1b781b451b031))).map Grid.toRows)
private def box27970_1_gram45_run0 : Option (Grid 12) := box27970_1_gram45_run0Rows.map Grid.ofRows
private theorem box27970_1_gram45_run0_eq : (box27970_1_gram44_left.bind (run row27970Orientation.signs 27 0xb0a660b565a3a0536372607276b170b1b781768161b0a3b963b961b8a0b696b473b471b494b381b3ba4353b143b150b1b781b451b031)) = box27970_1_gram45_run0 := by decide +kernel

private theorem box27970_1_gram45_run : box27970_1_gram44_left.bind (run row27970Orientation.signs 27 0xb0a660b565a3a0536372607276b170b1b781768161b0a3b963b961b8a0b696b473b471b494b381b3ba4353b143b150b1b781b451b031) = box27970_1_gram45_run0 :=
  box27970_1_gram45_run0_eq

def box27970_1_gram45 : Tree 12 := .close 27 0xb0a660b565a3a0536372607276b170b1b781768161b0a3b963b961b8a0b696b473b471b494b381b3ba4353b143b150b1b781b451b031
private theorem box27970_1_gram45_checked : box27970_1_gram45.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram44_left = true :=
  Tree.checkToFrom_close_eq box27970_1_gram45_run (by decide +kernel)

private def box27970_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram44_right.bind (run row27970Orientation.signs 32 0xb0a6a053605365b2a0b260b2ba62a06252b160b1b281a281827152b021b0a8b9b2a661b3ba53a253a143534152b063b9a39596b463b461b4b27494b381b353b143b152b150b1b781b451b031))).map Grid.toRows)
private def box27970_1_gram46_run0 : Option (Grid 12) := box27970_1_gram46_run0Rows.map Grid.ofRows
private theorem box27970_1_gram46_run0_eq : (box27970_1_gram44_right.bind (run row27970Orientation.signs 32 0xb0a6a053605365b2a0b260b2ba62a06252b160b1b281a281827152b021b0a8b9b2a661b3ba53a253a143534152b063b9a39596b463b461b4b27494b381b353b143b152b150b1b781b451b031)) = box27970_1_gram46_run0 := by decide +kernel

private def box27970_1_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram46_run0.bind (run row27970Orientation.signs 6 0xb0a6a053605365b2a0b260b2))).map Grid.toRows)
private def box27970_1_gram46_run32 : Option (Grid 12) := box27970_1_gram46_run32Rows.map Grid.ofRows
private theorem box27970_1_gram46_run32_eq : (box27970_1_gram46_run0.bind (run row27970Orientation.signs 6 0xb0a6a053605365b2a0b260b2)) = box27970_1_gram46_run32 := by decide +kernel

private theorem box27970_1_gram46_run : box27970_1_gram44_right.bind (run row27970Orientation.signs 38 0xb0a6a053605365b2a0b260b2ba62a06252b160b1b281a281827152b021b0a8b9b2a661b3ba53a253a143534152b063b9a39596b463b461b4b27494b381b353b143b152b150b1b781b451b031) = box27970_1_gram46_run32 :=
  run_from_eq row27970Orientation.signs 32 6 0xb0a6a053605365b2a0b260b2ba62a06252b160b1b281a281827152b021b0a8b9b2a661b3ba53a253a143534152b063b9a39596b463b461b4b27494b381b353b143b152b150b1b781b451b031 box27970_1_gram46_run0_eq (box27970_1_gram46_run32_eq)

def box27970_1_gram46 : Tree 12 := .close 38 0xb0a6a053605365b2a0b260b2ba62a06252b160b1b281a281827152b021b0a8b9b2a661b3ba53a253a143534152b063b9a39596b463b461b4b27494b381b353b143b152b150b1b781b451b031
private theorem box27970_1_gram46_checked : box27970_1_gram46.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram44_right = true :=
  Tree.checkToFrom_close_eq box27970_1_gram46_run (by decide +kernel)

def box27970_1_gram44 : Tree 12 := .split 2 0x73b898b3 1 11 (74007615705495) box27970_1_gram45 box27970_1_gram46
private theorem box27970_1_gram44_checked : box27970_1_gram44.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram43_left = true :=
  Tree.checkToFrom_split_eq box27970_1_gram44_run box27970_1_gram44_left_eq box27970_1_gram44_right_eq box27970_1_gram45_checked box27970_1_gram46_checked

private def box27970_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram43_right.bind (run row27970Orientation.signs 19 0x53a2a53252b03210a2b6b2a6a253ba43527121b0b2105210a3b9ba43504353b143b150b1b031))).map Grid.toRows)
private def box27970_1_gram47_run0 : Option (Grid 12) := box27970_1_gram47_run0Rows.map Grid.ofRows
private theorem box27970_1_gram47_run0_eq : (box27970_1_gram43_right.bind (run row27970Orientation.signs 19 0x53a2a53252b03210a2b6b2a6a253ba43527121b0b2105210a3b9ba43504353b143b150b1b031)) = box27970_1_gram47_run0 := by decide +kernel

private theorem box27970_1_gram47_run : box27970_1_gram43_right.bind (run row27970Orientation.signs 19 0x53a2a53252b03210a2b6b2a6a253ba43527121b0b2105210a3b9ba43504353b143b150b1b031) = box27970_1_gram47_run0 :=
  box27970_1_gram47_run0_eq

def box27970_1_gram47 : Tree 12 := .close 19 0x53a2a53252b03210a2b6b2a6a253ba43527121b0b2105210a3b9ba43504353b143b150b1b031
private theorem box27970_1_gram47_checked : box27970_1_gram47.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram43_right = true :=
  Tree.checkToFrom_close_eq box27970_1_gram47_run (by decide +kernel)

def box27970_1_gram43 : Tree 12 := .split 7 0xb274b04375b143b1b78143b8b451 3 11 (-85872992000668) box27970_1_gram44 box27970_1_gram47
private theorem box27970_1_gram43_checked : box27970_1_gram43.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram42_left = true :=
  Tree.checkToFrom_split_eq box27970_1_gram43_run box27970_1_gram43_left_eq box27970_1_gram43_right_eq box27970_1_gram44_checked box27970_1_gram47_checked

private def box27970_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram42_right.bind (run row27970Orientation.signs 19 0x5274b154b451754171b4b154b451b154b451b154b451b154b45185b4b15475b1b781b451b051))).map Grid.toRows)
private def box27970_1_gram48_run0 : Option (Grid 12) := box27970_1_gram48_run0Rows.map Grid.ofRows
private theorem box27970_1_gram48_run0_eq : (box27970_1_gram42_right.bind (run row27970Orientation.signs 19 0x5274b154b451754171b4b154b451b154b451b154b451b154b45185b4b15475b1b781b451b051)) = box27970_1_gram48_run0 := by decide +kernel

private theorem box27970_1_gram48_run : box27970_1_gram42_right.bind (run row27970Orientation.signs 19 0x5274b154b451754171b4b154b451b154b451b154b451b154b45185b4b15475b1b781b451b051) = box27970_1_gram48_run0 :=
  box27970_1_gram48_run0_eq

private def box27970_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram48_run0 0 0 3 11 (-85872992000668) false).map Grid.toRows)
private def box27970_1_gram48_left : Option (Grid 12) := box27970_1_gram48_leftRows.map Grid.ofRows
private theorem box27970_1_gram48_left_eq : splitChild? row27970Orientation.signs box27970_1_gram48_run0 0 0 3 11 (-85872992000668) false = box27970_1_gram48_left := by decide +kernel

private def box27970_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram48_run0 0 0 3 11 (-85872992000668) true).map Grid.toRows)
private def box27970_1_gram48_right : Option (Grid 12) := box27970_1_gram48_rightRows.map Grid.ofRows
private theorem box27970_1_gram48_right_eq : splitChild? row27970Orientation.signs box27970_1_gram48_run0 0 0 3 11 (-85872992000668) true = box27970_1_gram48_right := by decide +kernel

private def box27970_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram48_left.bind (run row27970Orientation.signs 20 0xb451b741754171b4b154b781b451a39571b4b154b781b451534143b871b4b15443b152b1b781b451))).map Grid.toRows)
private def box27970_1_gram49_run0 : Option (Grid 12) := box27970_1_gram49_run0Rows.map Grid.ofRows
private theorem box27970_1_gram49_run0_eq : (box27970_1_gram48_left.bind (run row27970Orientation.signs 20 0xb451b741754171b4b154b781b451a39571b4b154b781b451534143b871b4b15443b152b1b781b451)) = box27970_1_gram49_run0 := by decide +kernel

private theorem box27970_1_gram49_run : box27970_1_gram48_left.bind (run row27970Orientation.signs 20 0xb451b741754171b4b154b781b451a39571b4b154b781b451534143b871b4b15443b152b1b781b451) = box27970_1_gram49_run0 :=
  box27970_1_gram49_run0_eq

private def box27970_1_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram49_run0 0 0 3 11 (-97738368295839) false).map Grid.toRows)
private def box27970_1_gram49_left : Option (Grid 12) := box27970_1_gram49_leftRows.map Grid.ofRows
private theorem box27970_1_gram49_left_eq : splitChild? row27970Orientation.signs box27970_1_gram49_run0 0 0 3 11 (-97738368295839) false = box27970_1_gram49_left := by decide +kernel

private def box27970_1_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram49_run0 0 0 3 11 (-97738368295839) true).map Grid.toRows)
private def box27970_1_gram49_right : Option (Grid 12) := box27970_1_gram49_rightRows.map Grid.ofRows
private theorem box27970_1_gram49_right_eq : splitChild? row27970Orientation.signs box27970_1_gram49_run0 0 0 3 11 (-97738368295839) true = box27970_1_gram49_right := by decide +kernel

private def box27970_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram49_left.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a597a45274a753a25352b19281827152b042b021303210b2a692a632a592b45274ba53a25350b194b052b042b021b0a3b952b6b2a665a3ba53a253b05350b1a3b952b665a39083ba53b05350b18091a3b963b995b396835273ba53b05350b153414031a3b963b997b873b843b863b498b391b3ba53b05343b150b1b031))).map Grid.toRows)
private def box27970_1_gram50_run0 : Option (Grid 12) := box27970_1_gram50_run0Rows.map Grid.ofRows
private theorem box27970_1_gram50_run0_eq : (box27970_1_gram49_left.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a597a45274a753a25352b19281827152b042b021303210b2a692a632a592b45274ba53a25350b194b052b042b021b0a3b952b6b2a665a3ba53a253b05350b1a3b952b665a39083ba53b05350b18091a3b963b995b396835273ba53b05350b153414031a3b963b997b873b843b863b498b391b3ba53b05343b150b1b031)) = box27970_1_gram50_run0 := by decide +kernel

private def box27970_1_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram50_run0.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a597a45274a753a25352b19281827152b042b021303210b2a692a632a592b45274ba53a25350b194b052b042b021b0a3b952b6b2a665a3ba53a253b053))).map Grid.toRows)
private def box27970_1_gram50_run32 : Option (Grid 12) := box27970_1_gram50_run32Rows.map Grid.ofRows
private theorem box27970_1_gram50_run32_eq : (box27970_1_gram50_run0.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a597a45274a753a25352b19281827152b042b021303210b2a692a632a592b45274ba53a25350b194b052b042b021b0a3b952b6b2a665a3ba53a253b053)) = box27970_1_gram50_run32 := by decide +kernel

private def box27970_1_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram50_run32.bind (run row27970Orientation.signs 3 0x321032b92197))).map Grid.toRows)
private def box27970_1_gram50_run64 : Option (Grid 12) := box27970_1_gram50_run64Rows.map Grid.ofRows
private theorem box27970_1_gram50_run64_eq : (box27970_1_gram50_run32.bind (run row27970Orientation.signs 3 0x321032b92197)) = box27970_1_gram50_run64 := by decide +kernel

private theorem box27970_1_gram50_run : box27970_1_gram49_left.bind (run row27970Orientation.signs 67 0x321032b92197b2a692a597a45274a753a25352b19281827152b042b021303210b2a692a632a592b45274ba53a25350b194b052b042b021b0a3b952b6b2a665a3ba53a253b05350b1a3b952b665a39083ba53b05350b18091a3b963b995b396835273ba53b05350b153414031a3b963b997b873b843b863b498b391b3ba53b05343b150b1b031) = box27970_1_gram50_run64 :=
  run_from_eq row27970Orientation.signs 32 35 0x321032b92197b2a692a597a45274a753a25352b19281827152b042b021303210b2a692a632a592b45274ba53a25350b194b052b042b021b0a3b952b6b2a665a3ba53a253b05350b1a3b952b665a39083ba53b05350b18091a3b963b995b396835273ba53b05350b153414031a3b963b997b873b843b863b498b391b3ba53b05343b150b1b031 box27970_1_gram50_run0_eq (run_from_eq row27970Orientation.signs 32 3 0x321032b92197b2a692a597a45274a753a25352b19281827152b042b021303210b2a692a632a592b45274ba53a25350b194b052b042b021b0a3b952b6b2a665a3ba53a253b053 box27970_1_gram50_run32_eq (box27970_1_gram50_run64_eq))

def box27970_1_gram50 : Tree 12 := .close 67 0x321032b92197b2a692a597a45274a753a25352b19281827152b042b021303210b2a692a632a592b45274ba53a25350b194b052b042b021b0a3b952b6b2a665a3ba53a253b05350b1a3b952b665a39083ba53b05350b18091a3b963b995b396835273ba53b05350b153414031a3b963b997b873b843b863b498b391b3ba53b05343b150b1b031
private theorem box27970_1_gram50_checked : box27970_1_gram50.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram49_left = true :=
  Tree.checkToFrom_close_eq box27970_1_gram50_run (by decide +kernel)

private def box27970_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram49_right.bind (run row27970Orientation.signs 32 0x312032b92197b2a692a5a295527452b19281827152b042b021b092b792b6b2a6ba53a25350b140b197815341b031a3b997b891b898b395b391b381b3ba53b04353b143b1))).map Grid.toRows)
private def box27970_1_gram51_run0 : Option (Grid 12) := box27970_1_gram51_run0Rows.map Grid.ofRows
private theorem box27970_1_gram51_run0_eq : (box27970_1_gram49_right.bind (run row27970Orientation.signs 32 0x312032b92197b2a692a5a295527452b19281827152b042b021b092b792b6b2a6ba53a25350b140b197815341b031a3b997b891b898b395b391b381b3ba53b04353b143b1)) = box27970_1_gram51_run0 := by decide +kernel

private def box27970_1_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram51_run0.bind (run row27970Orientation.signs 2 0x312032b9))).map Grid.toRows)
private def box27970_1_gram51_run32 : Option (Grid 12) := box27970_1_gram51_run32Rows.map Grid.ofRows
private theorem box27970_1_gram51_run32_eq : (box27970_1_gram51_run0.bind (run row27970Orientation.signs 2 0x312032b9)) = box27970_1_gram51_run32 := by decide +kernel

private theorem box27970_1_gram51_run : box27970_1_gram49_right.bind (run row27970Orientation.signs 34 0x312032b92197b2a692a5a295527452b19281827152b042b021b092b792b6b2a6ba53a25350b140b197815341b031a3b997b891b898b395b391b381b3ba53b04353b143b1) = box27970_1_gram51_run32 :=
  run_from_eq row27970Orientation.signs 32 2 0x312032b92197b2a692a5a295527452b19281827152b042b021b092b792b6b2a6ba53a25350b140b197815341b031a3b997b891b898b395b391b381b3ba53b04353b143b1 box27970_1_gram51_run0_eq (box27970_1_gram51_run32_eq)

def box27970_1_gram51 : Tree 12 := .close 34 0x312032b92197b2a692a5a295527452b19281827152b042b021b092b792b6b2a6ba53a25350b140b197815341b031a3b997b891b898b395b391b381b3ba53b04353b143b1
private theorem box27970_1_gram51_checked : box27970_1_gram51.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram49_right = true :=
  Tree.checkToFrom_close_eq box27970_1_gram51_run (by decide +kernel)

def box27970_1_gram49 : Tree 12 := .split 20 0xb451b741754171b4b154b781b451a39571b4b154b781b451534143b871b4b15443b152b1b781b451 3 11 (-97738368295839) box27970_1_gram50 box27970_1_gram51
private theorem box27970_1_gram49_checked : box27970_1_gram49.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram48_left = true :=
  Tree.checkToFrom_split_eq box27970_1_gram49_run box27970_1_gram49_left_eq box27970_1_gram49_right_eq box27970_1_gram50_checked box27970_1_gram51_checked

private def box27970_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram48_right.bind (run row27970Orientation.signs 32 0xa520a2b952a992b85287a2b692b6b2a682a6a053a06252b160b150b1a2819281b2718271b74152b061b021b0a8b961a8b2a696b471b4a1849283ba53a25352b1b78182715271b45175415341b03121b0a8b994b861b8b2a6a39571b4b15498b385b391b381b3ba53a253a143b04385b184b153b143b152b150b1b781b451b031))).map Grid.toRows)
private def box27970_1_gram52_run0 : Option (Grid 12) := box27970_1_gram52_run0Rows.map Grid.ofRows
private theorem box27970_1_gram52_run0_eq : (box27970_1_gram48_right.bind (run row27970Orientation.signs 32 0xa520a2b952a992b85287a2b692b6b2a682a6a053a06252b160b150b1a2819281b2718271b74152b061b021b0a8b961a8b2a696b471b4a1849283ba53a25352b1b78182715271b45175415341b03121b0a8b994b861b8b2a6a39571b4b15498b385b391b381b3ba53a253a143b04385b184b153b143b152b150b1b781b451b031)) = box27970_1_gram52_run0 := by decide +kernel

private def box27970_1_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram52_run0.bind (run row27970Orientation.signs 32 0xa520a2b952a992b85287a2b692b6b2a682a6a053a06252b160b150b1a2819281b2718271b74152b061b021b0a8b961a8b2a696b471b4a1849283ba53a25352b1))).map Grid.toRows)
private def box27970_1_gram52_run32 : Option (Grid 12) := box27970_1_gram52_run32Rows.map Grid.ofRows
private theorem box27970_1_gram52_run32_eq : (box27970_1_gram52_run0.bind (run row27970Orientation.signs 32 0xa520a2b952a992b85287a2b692b6b2a682a6a053a06252b160b150b1a2819281b2718271b74152b061b021b0a8b961a8b2a696b471b4a1849283ba53a25352b1)) = box27970_1_gram52_run32 := by decide +kernel

private theorem box27970_1_gram52_run : box27970_1_gram48_right.bind (run row27970Orientation.signs 64 0xa520a2b952a992b85287a2b692b6b2a682a6a053a06252b160b150b1a2819281b2718271b74152b061b021b0a8b961a8b2a696b471b4a1849283ba53a25352b1b78182715271b45175415341b03121b0a8b994b861b8b2a6a39571b4b15498b385b391b381b3ba53a253a143b04385b184b153b143b152b150b1b781b451b031) = box27970_1_gram52_run32 :=
  run_from_eq row27970Orientation.signs 32 32 0xa520a2b952a992b85287a2b692b6b2a682a6a053a06252b160b150b1a2819281b2718271b74152b061b021b0a8b961a8b2a696b471b4a1849283ba53a25352b1b78182715271b45175415341b03121b0a8b994b861b8b2a6a39571b4b15498b385b391b381b3ba53a253a143b04385b184b153b143b152b150b1b781b451b031 box27970_1_gram52_run0_eq (box27970_1_gram52_run32_eq)

def box27970_1_gram52 : Tree 12 := .close 64 0xa520a2b952a992b85287a2b692b6b2a682a6a053a06252b160b150b1a2819281b2718271b74152b061b021b0a8b961a8b2a696b471b4a1849283ba53a25352b1b78182715271b45175415341b03121b0a8b994b861b8b2a6a39571b4b15498b385b391b381b3ba53a253a143b04385b184b153b143b152b150b1b781b451b031
private theorem box27970_1_gram52_checked : box27970_1_gram52.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram48_right = true :=
  Tree.checkToFrom_close_eq box27970_1_gram52_run (by decide +kernel)

def box27970_1_gram48 : Tree 12 := .split 19 0x5274b154b451754171b4b154b451b154b451b154b451b154b45185b4b15475b1b781b451b051 3 11 (-85872992000668) box27970_1_gram49 box27970_1_gram52
private theorem box27970_1_gram48_checked : box27970_1_gram48.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram42_right = true :=
  Tree.checkToFrom_split_eq box27970_1_gram48_run box27970_1_gram48_left_eq box27970_1_gram48_right_eq box27970_1_gram49_checked box27970_1_gram52_checked

def box27970_1_gram42 : Tree 12 := .split 2 0x75b4b451 1 11 (85872992000666) box27970_1_gram43 box27970_1_gram48
private theorem box27970_1_gram42_checked : box27970_1_gram42.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram34_right = true :=
  Tree.checkToFrom_split_eq box27970_1_gram42_run box27970_1_gram42_left_eq box27970_1_gram42_right_eq box27970_1_gram43_checked box27970_1_gram48_checked

def box27970_1_gram34 : Tree 12 := .split 0 0x0 1 11 (62142239410324) box27970_1_gram35 box27970_1_gram42
private theorem box27970_1_gram34_checked : box27970_1_gram34.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram33_left = true :=
  Tree.checkToFrom_split_eq box27970_1_gram34_run box27970_1_gram34_left_eq box27970_1_gram34_right_eq box27970_1_gram35_checked box27970_1_gram42_checked

private def box27970_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram33_right.bind (run row27970Orientation.signs 5 0xb39898b3b093b39898b3))).map Grid.toRows)
private def box27970_1_gram53_run0 : Option (Grid 12) := box27970_1_gram53_run0Rows.map Grid.ofRows
private theorem box27970_1_gram53_run0_eq : (box27970_1_gram33_right.bind (run row27970Orientation.signs 5 0xb39898b3b093b39898b3)) = box27970_1_gram53_run0 := by decide +kernel

private theorem box27970_1_gram53_run : box27970_1_gram33_right.bind (run row27970Orientation.signs 5 0xb39898b3b093b39898b3) = box27970_1_gram53_run0 :=
  box27970_1_gram53_run0_eq

private def box27970_1_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram53_run0 0 0 1 11 (62142239410324) false).map Grid.toRows)
private def box27970_1_gram53_left : Option (Grid 12) := box27970_1_gram53_leftRows.map Grid.ofRows
private theorem box27970_1_gram53_left_eq : splitChild? row27970Orientation.signs box27970_1_gram53_run0 0 0 1 11 (62142239410324) false = box27970_1_gram53_left := by decide +kernel

private def box27970_1_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram53_run0 0 0 1 11 (62142239410324) true).map Grid.toRows)
private def box27970_1_gram53_right : Option (Grid 12) := box27970_1_gram53_rightRows.map Grid.ofRows
private theorem box27970_1_gram53_right_eq : splitChild? row27970Orientation.signs box27970_1_gram53_run0 0 0 1 11 (62142239410324) true = box27970_1_gram53_right := by decide +kernel

private def box27970_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram53_left.bind (run row27970Orientation.signs 21 0xb261b23121808230321061a821a8a2b6a18682b380b3819361b0b210a8b991b8b39898b391b3ba53b031))).map Grid.toRows)
private def box27970_1_gram54_run0 : Option (Grid 12) := box27970_1_gram54_run0Rows.map Grid.ofRows
private theorem box27970_1_gram54_run0_eq : (box27970_1_gram53_left.bind (run row27970Orientation.signs 21 0xb261b23121808230321061a821a8a2b6a18682b380b3819361b0b210a8b991b8b39898b391b3ba53b031)) = box27970_1_gram54_run0 := by decide +kernel

private theorem box27970_1_gram54_run : box27970_1_gram53_left.bind (run row27970Orientation.signs 21 0xb261b23121808230321061a821a8a2b6a18682b380b3819361b0b210a8b991b8b39898b391b3ba53b031) = box27970_1_gram54_run0 :=
  box27970_1_gram54_run0_eq

def box27970_1_gram54 : Tree 12 := .close 21 0xb261b23121808230321061a821a8a2b6a18682b380b3819361b0b210a8b991b8b39898b391b3ba53b031
private theorem box27970_1_gram54_checked : box27970_1_gram54.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram53_left = true :=
  Tree.checkToFrom_close_eq box27970_1_gram54_run (by decide +kernel)

private def box27970_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram53_right.bind (run row27970Orientation.signs 8 0xa8b9a3b9b39898b3b39898b3ba5391b8))).map Grid.toRows)
private def box27970_1_gram55_run0 : Option (Grid 12) := box27970_1_gram55_run0Rows.map Grid.ofRows
private theorem box27970_1_gram55_run0_eq : (box27970_1_gram53_right.bind (run row27970Orientation.signs 8 0xa8b9a3b9b39898b3b39898b3ba5391b8)) = box27970_1_gram55_run0 := by decide +kernel

private theorem box27970_1_gram55_run : box27970_1_gram53_right.bind (run row27970Orientation.signs 8 0xa8b9a3b9b39898b3b39898b3ba5391b8) = box27970_1_gram55_run0 :=
  box27970_1_gram55_run0_eq

private def box27970_1_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram55_run0 0 0 1 11 (85872992000666) false).map Grid.toRows)
private def box27970_1_gram55_left : Option (Grid 12) := box27970_1_gram55_leftRows.map Grid.ofRows
private theorem box27970_1_gram55_left_eq : splitChild? row27970Orientation.signs box27970_1_gram55_run0 0 0 1 11 (85872992000666) false = box27970_1_gram55_left := by decide +kernel

private def box27970_1_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_1_gram55_run0 0 0 1 11 (85872992000666) true).map Grid.toRows)
private def box27970_1_gram55_right : Option (Grid 12) := box27970_1_gram55_rightRows.map Grid.ofRows
private theorem box27970_1_gram55_right_eq : splitChild? row27970Orientation.signs box27970_1_gram55_run0 0 0 1 11 (85872992000666) true = box27970_1_gram55_right := by decide +kernel

private def box27970_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram55_left.bind (run row27970Orientation.signs 18 0xb26161b021b0b21061a860a8a0b6b2a6a19494b391b381b380b3ba43a04343b1b451b031))).map Grid.toRows)
private def box27970_1_gram56_run0 : Option (Grid 12) := box27970_1_gram56_run0Rows.map Grid.ofRows
private theorem box27970_1_gram56_run0_eq : (box27970_1_gram55_left.bind (run row27970Orientation.signs 18 0xb26161b021b0b21061a860a8a0b6b2a6a19494b391b381b380b3ba43a04343b1b451b031)) = box27970_1_gram56_run0 := by decide +kernel

private theorem box27970_1_gram56_run : box27970_1_gram55_left.bind (run row27970Orientation.signs 18 0xb26161b021b0b21061a860a8a0b6b2a6a19494b391b381b380b3ba43a04343b1b451b031) = box27970_1_gram56_run0 :=
  box27970_1_gram56_run0_eq

def box27970_1_gram56 : Tree 12 := .close 18 0xb26161b021b0b21061a860a8a0b6b2a6a19494b391b381b380b3ba43a04343b1b451b031
private theorem box27970_1_gram56_checked : box27970_1_gram56.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram55_left = true :=
  Tree.checkToFrom_close_eq box27970_1_gram56_run (by decide +kernel)

private def box27970_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_1_gram55_right.bind (run row27970Orientation.signs 17 0x706260b170919781768161b097b861a871b4a184b15491b381b384b1b781b451b031))).map Grid.toRows)
private def box27970_1_gram57_run0 : Option (Grid 12) := box27970_1_gram57_run0Rows.map Grid.ofRows
private theorem box27970_1_gram57_run0_eq : (box27970_1_gram55_right.bind (run row27970Orientation.signs 17 0x706260b170919781768161b097b861a871b4a184b15491b381b384b1b781b451b031)) = box27970_1_gram57_run0 := by decide +kernel

private theorem box27970_1_gram57_run : box27970_1_gram55_right.bind (run row27970Orientation.signs 17 0x706260b170919781768161b097b861a871b4a184b15491b381b384b1b781b451b031) = box27970_1_gram57_run0 :=
  box27970_1_gram57_run0_eq

def box27970_1_gram57 : Tree 12 := .close 17 0x706260b170919781768161b097b861a871b4a184b15491b381b384b1b781b451b031
private theorem box27970_1_gram57_checked : box27970_1_gram57.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram55_right = true :=
  Tree.checkToFrom_close_eq box27970_1_gram57_run (by decide +kernel)

def box27970_1_gram55 : Tree 12 := .split 8 0xa8b9a3b9b39898b3b39898b3ba5391b8 1 11 (85872992000666) box27970_1_gram56 box27970_1_gram57
private theorem box27970_1_gram55_checked : box27970_1_gram55.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram53_right = true :=
  Tree.checkToFrom_split_eq box27970_1_gram55_run box27970_1_gram55_left_eq box27970_1_gram55_right_eq box27970_1_gram56_checked box27970_1_gram57_checked

def box27970_1_gram53 : Tree 12 := .split 5 0xb39898b3b093b39898b3 1 11 (62142239410324) box27970_1_gram54 box27970_1_gram55
private theorem box27970_1_gram53_checked : box27970_1_gram53.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram33_right = true :=
  Tree.checkToFrom_split_eq box27970_1_gram53_run box27970_1_gram53_left_eq box27970_1_gram53_right_eq box27970_1_gram54_checked box27970_1_gram55_checked

def box27970_1_gram33 : Tree 12 := .split 1 0xb093 3 11 (-62142239410325) box27970_1_gram34 box27970_1_gram53
theorem box27970_1_gram33_checked : box27970_1_gram33.checkToFrom row27970Orientation.signs (fun _ => false) box27970_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27970_1_gram33_run box27970_1_gram33_left_eq box27970_1_gram33_right_eq box27970_1_gram34_checked box27970_1_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
