module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box05.Bounds

/-! # Gram checks for row 12268 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12268_5_gram14_run : box12268_5_gram2_right.bind (run row12268Orientation.signs 0 0x0) = box12268_5_gram2_right :=
  run_from_zero row12268Orientation.signs 0 box12268_5_gram2_right

private def box12268_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram2_right 0 0 6 8 (-65738790323292) false).map Grid.toRows)
private def box12268_5_gram14_left : Option (Grid 12) := box12268_5_gram14_leftRows.map Grid.ofRows
private theorem box12268_5_gram14_left_eq : splitChild? row12268Orientation.signs box12268_5_gram2_right 0 0 6 8 (-65738790323292) false = box12268_5_gram14_left := by decide +kernel

private def box12268_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram2_right 0 0 6 8 (-65738790323292) true).map Grid.toRows)
private def box12268_5_gram14_right : Option (Grid 12) := box12268_5_gram14_rightRows.map Grid.ofRows
private theorem box12268_5_gram14_right_eq : splitChild? row12268Orientation.signs box12268_5_gram2_right 0 0 6 8 (-65738790323292) true = box12268_5_gram14_right := by decide +kernel

private theorem box12268_5_gram15_run : box12268_5_gram14_left.bind (run row12268Orientation.signs 0 0x0) = box12268_5_gram14_left :=
  run_from_zero row12268Orientation.signs 0 box12268_5_gram14_left

private def box12268_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram14_left 0 0 6 11 (-65738790323292) false).map Grid.toRows)
private def box12268_5_gram15_left : Option (Grid 12) := box12268_5_gram15_leftRows.map Grid.ofRows
private theorem box12268_5_gram15_left_eq : splitChild? row12268Orientation.signs box12268_5_gram14_left 0 0 6 11 (-65738790323292) false = box12268_5_gram15_left := by decide +kernel

private def box12268_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram14_left 0 0 6 11 (-65738790323292) true).map Grid.toRows)
private def box12268_5_gram15_right : Option (Grid 12) := box12268_5_gram15_rightRows.map Grid.ofRows
private theorem box12268_5_gram15_right_eq : splitChild? row12268Orientation.signs box12268_5_gram14_left 0 0 6 11 (-65738790323292) true = box12268_5_gram15_right := by decide +kernel

private def box12268_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram15_left.bind (run row12268Orientation.signs 3 0xa7b692b6b386))).map Grid.toRows)
private def box12268_5_gram16_run0 : Option (Grid 12) := box12268_5_gram16_run0Rows.map Grid.ofRows
private theorem box12268_5_gram16_run0_eq : (box12268_5_gram15_left.bind (run row12268Orientation.signs 3 0xa7b692b6b386)) = box12268_5_gram16_run0 := by decide +kernel

private theorem box12268_5_gram16_run : box12268_5_gram15_left.bind (run row12268Orientation.signs 3 0xa7b692b6b386) = box12268_5_gram16_run0 :=
  box12268_5_gram16_run0_eq

private def box12268_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram16_run0 0 0 6 8 (-89116408366095) false).map Grid.toRows)
private def box12268_5_gram16_left : Option (Grid 12) := box12268_5_gram16_leftRows.map Grid.ofRows
private theorem box12268_5_gram16_left_eq : splitChild? row12268Orientation.signs box12268_5_gram16_run0 0 0 6 8 (-89116408366095) false = box12268_5_gram16_left := by decide +kernel

private def box12268_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram16_run0 0 0 6 8 (-89116408366095) true).map Grid.toRows)
private def box12268_5_gram16_right : Option (Grid 12) := box12268_5_gram16_rightRows.map Grid.ofRows
private theorem box12268_5_gram16_right_eq : splitChild? row12268Orientation.signs box12268_5_gram16_run0 0 0 6 8 (-89116408366095) true = box12268_5_gram16_right := by decide +kernel

private def box12268_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram16_left.bind (run row12268Orientation.signs 32 0x91a4a18391b2b1a28162a3212130321061bab19791a4a194b183a18391b281a2a321a194b183a9b291b281a22130321032b8928682b5b285a194b183a9b291b281a22130321032b882b5b285a194a9b291b2213032b8928682b5b28582b5b285b183b17381736173a3b763b782b687a6b386a386))).map Grid.toRows)
private def box12268_5_gram17_run0 : Option (Grid 12) := box12268_5_gram17_run0Rows.map Grid.ofRows
private theorem box12268_5_gram17_run0_eq : (box12268_5_gram16_left.bind (run row12268Orientation.signs 32 0x91a4a18391b2b1a28162a3212130321061bab19791a4a194b183a18391b281a2a321a194b183a9b291b281a22130321032b8928682b5b285a194b183a9b291b281a22130321032b882b5b285a194a9b291b2213032b8928682b5b28582b5b285b183b17381736173a3b763b782b687a6b386a386)) = box12268_5_gram17_run0 := by decide +kernel

private def box12268_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram17_run0.bind (run row12268Orientation.signs 26 0x91a4a18391b2b1a28162a3212130321061bab19791a4a194b183a18391b281a2a321a194b183a9b291b281a22130321032b89286))).map Grid.toRows)
private def box12268_5_gram17_run32 : Option (Grid 12) := box12268_5_gram17_run32Rows.map Grid.ofRows
private theorem box12268_5_gram17_run32_eq : (box12268_5_gram17_run0.bind (run row12268Orientation.signs 26 0x91a4a18391b2b1a28162a3212130321061bab19791a4a194b183a18391b281a2a321a194b183a9b291b281a22130321032b89286)) = box12268_5_gram17_run32 := by decide +kernel

private theorem box12268_5_gram17_run : box12268_5_gram16_left.bind (run row12268Orientation.signs 58 0x91a4a18391b2b1a28162a3212130321061bab19791a4a194b183a18391b281a2a321a194b183a9b291b281a22130321032b8928682b5b285a194b183a9b291b281a22130321032b882b5b285a194a9b291b2213032b8928682b5b28582b5b285b183b17381736173a3b763b782b687a6b386a386) = box12268_5_gram17_run32 :=
  run_from_eq row12268Orientation.signs 32 26 0x91a4a18391b2b1a28162a3212130321061bab19791a4a194b183a18391b281a2a321a194b183a9b291b281a22130321032b8928682b5b285a194b183a9b291b281a22130321032b882b5b285a194a9b291b2213032b8928682b5b28582b5b285b183b17381736173a3b763b782b687a6b386a386 box12268_5_gram17_run0_eq (box12268_5_gram17_run32_eq)

def box12268_5_gram17 : Tree 12 := .close 58 0x91a4a18391b2b1a28162a3212130321061bab19791a4a194b183a18391b281a2a321a194b183a9b291b281a22130321032b8928682b5b285a194b183a9b291b281a22130321032b882b5b285a194a9b291b2213032b8928682b5b28582b5b285b183b17381736173a3b763b782b687a6b386a386
private theorem box12268_5_gram17_checked : box12268_5_gram17.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box12268_5_gram17_run (by decide +kernel)

private def box12268_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram16_right.bind (run row12268Orientation.signs 3 0xb2969286a386))).map Grid.toRows)
private def box12268_5_gram18_run0 : Option (Grid 12) := box12268_5_gram18_run0Rows.map Grid.ofRows
private theorem box12268_5_gram18_run0_eq : (box12268_5_gram16_right.bind (run row12268Orientation.signs 3 0xb2969286a386)) = box12268_5_gram18_run0 := by decide +kernel

private theorem box12268_5_gram18_run : box12268_5_gram16_right.bind (run row12268Orientation.signs 3 0xb2969286a386) = box12268_5_gram18_run0 :=
  box12268_5_gram18_run0_eq

private def box12268_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram18_run0 0 0 6 11 (-89116408366095) false).map Grid.toRows)
private def box12268_5_gram18_left : Option (Grid 12) := box12268_5_gram18_leftRows.map Grid.ofRows
private theorem box12268_5_gram18_left_eq : splitChild? row12268Orientation.signs box12268_5_gram18_run0 0 0 6 11 (-89116408366095) false = box12268_5_gram18_left := by decide +kernel

private def box12268_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram18_run0 0 0 6 11 (-89116408366095) true).map Grid.toRows)
private def box12268_5_gram18_right : Option (Grid 12) := box12268_5_gram18_rightRows.map Grid.ofRows
private theorem box12268_5_gram18_right_eq : splitChild? row12268Orientation.signs box12268_5_gram18_run0 0 0 6 11 (-89116408366095) true = box12268_5_gram18_right := by decide +kernel

private def box12268_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram18_left.bind (run row12268Orientation.signs 32 0x917491b2b1a27192b132a13297212130321072b932b82197928682b5b28591a4a194a9b291b2a1322130321072b932b8928682b5b285213074a6328682b5b285b183817364b9a3b763b7a7b687b692b682b672b6b38682b5))).map Grid.toRows)
private def box12268_5_gram19_run0 : Option (Grid 12) := box12268_5_gram19_run0Rows.map Grid.ofRows
private theorem box12268_5_gram19_run0_eq : (box12268_5_gram18_left.bind (run row12268Orientation.signs 32 0x917491b2b1a27192b132a13297212130321072b932b82197928682b5b28591a4a194a9b291b2a1322130321072b932b8928682b5b285213074a6328682b5b285b183817364b9a3b763b7a7b687b692b682b672b6b38682b5)) = box12268_5_gram19_run0 := by decide +kernel

private def box12268_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram19_run0.bind (run row12268Orientation.signs 12 0x917491b2b1a27192b132a13297212130321072b932b82197))).map Grid.toRows)
private def box12268_5_gram19_run32 : Option (Grid 12) := box12268_5_gram19_run32Rows.map Grid.ofRows
private theorem box12268_5_gram19_run32_eq : (box12268_5_gram19_run0.bind (run row12268Orientation.signs 12 0x917491b2b1a27192b132a13297212130321072b932b82197)) = box12268_5_gram19_run32 := by decide +kernel

private theorem box12268_5_gram19_run : box12268_5_gram18_left.bind (run row12268Orientation.signs 44 0x917491b2b1a27192b132a13297212130321072b932b82197928682b5b28591a4a194a9b291b2a1322130321072b932b8928682b5b285213074a6328682b5b285b183817364b9a3b763b7a7b687b692b682b672b6b38682b5) = box12268_5_gram19_run32 :=
  run_from_eq row12268Orientation.signs 32 12 0x917491b2b1a27192b132a13297212130321072b932b82197928682b5b28591a4a194a9b291b2a1322130321072b932b8928682b5b285213074a6328682b5b285b183817364b9a3b763b7a7b687b692b682b672b6b38682b5 box12268_5_gram19_run0_eq (box12268_5_gram19_run32_eq)

def box12268_5_gram19 : Tree 12 := .close 44 0x917491b2b1a27192b132a13297212130321072b932b82197928682b5b28591a4a194a9b291b2a1322130321072b932b8928682b5b285213074a6328682b5b285b183817364b9a3b763b7a7b687b692b682b672b6b38682b5
private theorem box12268_5_gram19_checked : box12268_5_gram19.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box12268_5_gram19_run (by decide +kernel)

private def box12268_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram18_right.bind (run row12268Orientation.signs 5 0xa9b7a3b7a8b6a7b672b6))).map Grid.toRows)
private def box12268_5_gram20_run0 : Option (Grid 12) := box12268_5_gram20_run0Rows.map Grid.ofRows
private theorem box12268_5_gram20_run0_eq : (box12268_5_gram18_right.bind (run row12268Orientation.signs 5 0xa9b7a3b7a8b6a7b672b6)) = box12268_5_gram20_run0 := by decide +kernel

private theorem box12268_5_gram20_run : box12268_5_gram18_right.bind (run row12268Orientation.signs 5 0xa9b7a3b7a8b6a7b672b6) = box12268_5_gram20_run0 :=
  box12268_5_gram20_run0_eq

private def box12268_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram20_run0 0 0 6 8 (-77427599344694) false).map Grid.toRows)
private def box12268_5_gram20_left : Option (Grid 12) := box12268_5_gram20_leftRows.map Grid.ofRows
private theorem box12268_5_gram20_left_eq : splitChild? row12268Orientation.signs box12268_5_gram20_run0 0 0 6 8 (-77427599344694) false = box12268_5_gram20_left := by decide +kernel

private def box12268_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram20_run0 0 0 6 8 (-77427599344694) true).map Grid.toRows)
private def box12268_5_gram20_right : Option (Grid 12) := box12268_5_gram20_rightRows.map Grid.ofRows
private theorem box12268_5_gram20_right_eq : splitChild? row12268Orientation.signs box12268_5_gram20_run0 0 0 6 8 (-77427599344694) true = box12268_5_gram20_right := by decide +kernel

private def box12268_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram20_left.bind (run row12268Orientation.signs 15 0x6583536263523210219772969286826591a465b863b7a9b697a6b986a986))).map Grid.toRows)
private def box12268_5_gram21_run0 : Option (Grid 12) := box12268_5_gram21_run0Rows.map Grid.ofRows
private theorem box12268_5_gram21_run0_eq : (box12268_5_gram20_left.bind (run row12268Orientation.signs 15 0x6583536263523210219772969286826591a465b863b7a9b697a6b986a986)) = box12268_5_gram21_run0 := by decide +kernel

private theorem box12268_5_gram21_run : box12268_5_gram20_left.bind (run row12268Orientation.signs 15 0x6583536263523210219772969286826591a465b863b7a9b697a6b986a986) = box12268_5_gram21_run0 :=
  box12268_5_gram21_run0_eq

def box12268_5_gram21 : Tree 12 := .close 15 0x6583536263523210219772969286826591a465b863b7a9b697a6b986a986
private theorem box12268_5_gram21_checked : box12268_5_gram21.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box12268_5_gram21_run (by decide +kernel)

private def box12268_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram20_right.bind (run row12268Orientation.signs 15 0x719272912130321032a8219772969286826591a465b8a8b697a6a986a386))).map Grid.toRows)
private def box12268_5_gram22_run0 : Option (Grid 12) := box12268_5_gram22_run0Rows.map Grid.ofRows
private theorem box12268_5_gram22_run0_eq : (box12268_5_gram20_right.bind (run row12268Orientation.signs 15 0x719272912130321032a8219772969286826591a465b8a8b697a6a986a386)) = box12268_5_gram22_run0 := by decide +kernel

private theorem box12268_5_gram22_run : box12268_5_gram20_right.bind (run row12268Orientation.signs 15 0x719272912130321032a8219772969286826591a465b8a8b697a6a986a386) = box12268_5_gram22_run0 :=
  box12268_5_gram22_run0_eq

def box12268_5_gram22 : Tree 12 := .close 15 0x719272912130321032a8219772969286826591a465b8a8b697a6a986a386
private theorem box12268_5_gram22_checked : box12268_5_gram22.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box12268_5_gram22_run (by decide +kernel)

def box12268_5_gram20 : Tree 12 := .split 5 0xa9b7a3b7a8b6a7b672b6 6 8 (-77427599344694) box12268_5_gram21 box12268_5_gram22
private theorem box12268_5_gram20_checked : box12268_5_gram20.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box12268_5_gram20_run box12268_5_gram20_left_eq box12268_5_gram20_right_eq box12268_5_gram21_checked box12268_5_gram22_checked

def box12268_5_gram18 : Tree 12 := .split 3 0xb2969286a386 6 11 (-89116408366095) box12268_5_gram19 box12268_5_gram20
private theorem box12268_5_gram18_checked : box12268_5_gram18.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box12268_5_gram18_run box12268_5_gram18_left_eq box12268_5_gram18_right_eq box12268_5_gram19_checked box12268_5_gram20_checked

def box12268_5_gram16 : Tree 12 := .split 3 0xa7b692b6b386 6 8 (-89116408366095) box12268_5_gram17 box12268_5_gram18
private theorem box12268_5_gram16_checked : box12268_5_gram16.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box12268_5_gram16_run box12268_5_gram16_left_eq box12268_5_gram16_right_eq box12268_5_gram17_checked box12268_5_gram18_checked

private def box12268_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram15_right.bind (run row12268Orientation.signs 32 0x219792b672b67296928682b5b28591a482a3a13221303210219791a4a197a9b692b672b697a691a4a1838173a3b7b6a7a9b6a8b6a7b687b6b3869286b6a7a7b6b6a7a7b6a9b7b6a7a7b6))).map Grid.toRows)
private def box12268_5_gram23_run0 : Option (Grid 12) := box12268_5_gram23_run0Rows.map Grid.ofRows
private theorem box12268_5_gram23_run0_eq : (box12268_5_gram15_right.bind (run row12268Orientation.signs 32 0x219792b672b67296928682b5b28591a482a3a13221303210219791a4a197a9b692b672b697a691a4a1838173a3b7b6a7a9b6a8b6a7b687b6b3869286b6a7a7b6b6a7a7b6a9b7b6a7a7b6)) = box12268_5_gram23_run0 := by decide +kernel

private def box12268_5_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram23_run0.bind (run row12268Orientation.signs 5 0x219792b672b672969286))).map Grid.toRows)
private def box12268_5_gram23_run32 : Option (Grid 12) := box12268_5_gram23_run32Rows.map Grid.ofRows
private theorem box12268_5_gram23_run32_eq : (box12268_5_gram23_run0.bind (run row12268Orientation.signs 5 0x219792b672b672969286)) = box12268_5_gram23_run32 := by decide +kernel

private theorem box12268_5_gram23_run : box12268_5_gram15_right.bind (run row12268Orientation.signs 37 0x219792b672b67296928682b5b28591a482a3a13221303210219791a4a197a9b692b672b697a691a4a1838173a3b7b6a7a9b6a8b6a7b687b6b3869286b6a7a7b6b6a7a7b6a9b7b6a7a7b6) = box12268_5_gram23_run32 :=
  run_from_eq row12268Orientation.signs 32 5 0x219792b672b67296928682b5b28591a482a3a13221303210219791a4a197a9b692b672b697a691a4a1838173a3b7b6a7a9b6a8b6a7b687b6b3869286b6a7a7b6b6a7a7b6a9b7b6a7a7b6 box12268_5_gram23_run0_eq (box12268_5_gram23_run32_eq)

def box12268_5_gram23 : Tree 12 := .close 37 0x219792b672b67296928682b5b28591a482a3a13221303210219791a4a197a9b692b672b697a691a4a1838173a3b7b6a7a9b6a8b6a7b687b6b3869286b6a7a7b6b6a7a7b6a9b7b6a7a7b6
private theorem box12268_5_gram23_checked : box12268_5_gram23.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box12268_5_gram23_run (by decide +kernel)

def box12268_5_gram15 : Tree 12 := .split 0 0x0 6 11 (-65738790323292) box12268_5_gram16 box12268_5_gram23
private theorem box12268_5_gram15_checked : box12268_5_gram15.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box12268_5_gram15_run box12268_5_gram15_left_eq box12268_5_gram15_right_eq box12268_5_gram16_checked box12268_5_gram23_checked

private theorem box12268_5_gram24_run : box12268_5_gram14_right.bind (run row12268Orientation.signs 0 0x0) = box12268_5_gram14_right :=
  run_from_zero row12268Orientation.signs 0 box12268_5_gram14_right

private def box12268_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram14_right 0 0 6 11 (-65738790323292) false).map Grid.toRows)
private def box12268_5_gram24_left : Option (Grid 12) := box12268_5_gram24_leftRows.map Grid.ofRows
private theorem box12268_5_gram24_left_eq : splitChild? row12268Orientation.signs box12268_5_gram14_right 0 0 6 11 (-65738790323292) false = box12268_5_gram24_left := by decide +kernel

private def box12268_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram14_right 0 0 6 11 (-65738790323292) true).map Grid.toRows)
private def box12268_5_gram24_right : Option (Grid 12) := box12268_5_gram24_rightRows.map Grid.ofRows
private theorem box12268_5_gram24_right_eq : splitChild? row12268Orientation.signs box12268_5_gram14_right 0 0 6 11 (-65738790323292) true = box12268_5_gram24_right := by decide +kernel

private theorem box12268_5_gram25_run : box12268_5_gram24_left.bind (run row12268Orientation.signs 0 0x0) = box12268_5_gram24_left :=
  run_from_zero row12268Orientation.signs 0 box12268_5_gram24_left

private def box12268_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram24_left 0 0 6 8 (-42361172280489) false).map Grid.toRows)
private def box12268_5_gram25_left : Option (Grid 12) := box12268_5_gram25_leftRows.map Grid.ofRows
private theorem box12268_5_gram25_left_eq : splitChild? row12268Orientation.signs box12268_5_gram24_left 0 0 6 8 (-42361172280489) false = box12268_5_gram25_left := by decide +kernel

private def box12268_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram24_left 0 0 6 8 (-42361172280489) true).map Grid.toRows)
private def box12268_5_gram25_right : Option (Grid 12) := box12268_5_gram25_rightRows.map Grid.ofRows
private theorem box12268_5_gram25_right_eq : splitChild? row12268Orientation.signs box12268_5_gram24_left 0 0 6 8 (-42361172280489) true = box12268_5_gram25_right := by decide +kernel

private theorem box12268_5_gram26_run : box12268_5_gram25_left.bind (run row12268Orientation.signs 0 0x0) = box12268_5_gram25_left :=
  run_from_zero row12268Orientation.signs 0 box12268_5_gram25_left

private def box12268_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram25_left 0 0 6 11 (-89116408366095) false).map Grid.toRows)
private def box12268_5_gram26_left : Option (Grid 12) := box12268_5_gram26_leftRows.map Grid.ofRows
private theorem box12268_5_gram26_left_eq : splitChild? row12268Orientation.signs box12268_5_gram25_left 0 0 6 11 (-89116408366095) false = box12268_5_gram26_left := by decide +kernel

private def box12268_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram25_left 0 0 6 11 (-89116408366095) true).map Grid.toRows)
private def box12268_5_gram26_right : Option (Grid 12) := box12268_5_gram26_rightRows.map Grid.ofRows
private theorem box12268_5_gram26_right_eq : splitChild? row12268Orientation.signs box12268_5_gram25_left 0 0 6 11 (-89116408366095) true = box12268_5_gram26_right := by decide +kernel

private def box12268_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram26_left.bind (run row12268Orientation.signs 3 0x63b7a7b6b386))).map Grid.toRows)
private def box12268_5_gram27_run0 : Option (Grid 12) := box12268_5_gram27_run0Rows.map Grid.ofRows
private theorem box12268_5_gram27_run0_eq : (box12268_5_gram26_left.bind (run row12268Orientation.signs 3 0x63b7a7b6b386)) = box12268_5_gram27_run0 := by decide +kernel

private theorem box12268_5_gram27_run : box12268_5_gram26_left.bind (run row12268Orientation.signs 3 0x63b7a7b6b386) = box12268_5_gram27_run0 :=
  box12268_5_gram27_run0_eq

private def box12268_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram27_run0 0 0 6 8 (-54049981301891) false).map Grid.toRows)
private def box12268_5_gram27_left : Option (Grid 12) := box12268_5_gram27_leftRows.map Grid.ofRows
private theorem box12268_5_gram27_left_eq : splitChild? row12268Orientation.signs box12268_5_gram27_run0 0 0 6 8 (-54049981301891) false = box12268_5_gram27_left := by decide +kernel

private def box12268_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram27_run0 0 0 6 8 (-54049981301891) true).map Grid.toRows)
private def box12268_5_gram27_right : Option (Grid 12) := box12268_5_gram27_rightRows.map Grid.ofRows
private theorem box12268_5_gram27_right_eq : splitChild? row12268Orientation.signs box12268_5_gram27_run0 0 0 6 8 (-54049981301891) true = box12268_5_gram27_right := by decide +kernel

private def box12268_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram27_left.bind (run row12268Orientation.signs 14 0x9386937591a453b897a6a9869586b38665b8a9b763b7a8b6b986b386))).map Grid.toRows)
private def box12268_5_gram28_run0 : Option (Grid 12) := box12268_5_gram28_run0Rows.map Grid.ofRows
private theorem box12268_5_gram28_run0_eq : (box12268_5_gram27_left.bind (run row12268Orientation.signs 14 0x9386937591a453b897a6a9869586b38665b8a9b763b7a8b6b986b386)) = box12268_5_gram28_run0 := by decide +kernel

private theorem box12268_5_gram28_run : box12268_5_gram27_left.bind (run row12268Orientation.signs 14 0x9386937591a453b897a6a9869586b38665b8a9b763b7a8b6b986b386) = box12268_5_gram28_run0 :=
  box12268_5_gram28_run0_eq

private def box12268_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram28_run0 0 0 6 11 (-100805217387497) false).map Grid.toRows)
private def box12268_5_gram28_left : Option (Grid 12) := box12268_5_gram28_leftRows.map Grid.ofRows
private theorem box12268_5_gram28_left_eq : splitChild? row12268Orientation.signs box12268_5_gram28_run0 0 0 6 11 (-100805217387497) false = box12268_5_gram28_left := by decide +kernel

private def box12268_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram28_run0 0 0 6 11 (-100805217387497) true).map Grid.toRows)
private def box12268_5_gram28_right : Option (Grid 12) := box12268_5_gram28_rightRows.map Grid.ofRows
private theorem box12268_5_gram28_right_eq : splitChild? row12268Orientation.signs box12268_5_gram28_run0 0 0 6 11 (-100805217387497) true = box12268_5_gram28_right := by decide +kernel

private def box12268_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram28_left.bind (run row12268Orientation.signs 13 0xa17661a4a19491838173617364b964a963b7a197a7b687b6b386))).map Grid.toRows)
private def box12268_5_gram29_run0 : Option (Grid 12) := box12268_5_gram29_run0Rows.map Grid.ofRows
private theorem box12268_5_gram29_run0_eq : (box12268_5_gram28_left.bind (run row12268Orientation.signs 13 0xa17661a4a19491838173617364b964a963b7a197a7b687b6b386)) = box12268_5_gram29_run0 := by decide +kernel

private theorem box12268_5_gram29_run : box12268_5_gram28_left.bind (run row12268Orientation.signs 13 0xa17661a4a19491838173617364b964a963b7a197a7b687b6b386) = box12268_5_gram29_run0 :=
  box12268_5_gram29_run0_eq

def box12268_5_gram29 : Tree 12 := .close 13 0xa17661a4a19491838173617364b964a963b7a197a7b687b6b386
private theorem box12268_5_gram29_checked : box12268_5_gram29.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box12268_5_gram29_run (by decide +kernel)

private def box12268_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram28_right.bind (run row12268Orientation.signs 16 0x21b9b198b197b2869286826591a4a194b183817365b8a197a9b6a7b687b6b986))).map Grid.toRows)
private def box12268_5_gram30_run0 : Option (Grid 12) := box12268_5_gram30_run0Rows.map Grid.ofRows
private theorem box12268_5_gram30_run0_eq : (box12268_5_gram28_right.bind (run row12268Orientation.signs 16 0x21b9b198b197b2869286826591a4a194b183817365b8a197a9b6a7b687b6b986)) = box12268_5_gram30_run0 := by decide +kernel

private theorem box12268_5_gram30_run : box12268_5_gram28_right.bind (run row12268Orientation.signs 16 0x21b9b198b197b2869286826591a4a194b183817365b8a197a9b6a7b687b6b986) = box12268_5_gram30_run0 :=
  box12268_5_gram30_run0_eq

def box12268_5_gram30 : Tree 12 := .close 16 0x21b9b198b197b2869286826591a4a194b183817365b8a197a9b6a7b687b6b986
private theorem box12268_5_gram30_checked : box12268_5_gram30.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box12268_5_gram30_run (by decide +kernel)

def box12268_5_gram28 : Tree 12 := .split 14 0x9386937591a453b897a6a9869586b38665b8a9b763b7a8b6b986b386 6 11 (-100805217387497) box12268_5_gram29 box12268_5_gram30
private theorem box12268_5_gram28_checked : box12268_5_gram28.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box12268_5_gram28_run box12268_5_gram28_left_eq box12268_5_gram28_right_eq box12268_5_gram29_checked box12268_5_gram30_checked

private def box12268_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram27_right.bind (run row12268Orientation.signs 21 0x312021b9b197b1a491a4a1322130a986b286a28692863286826565b8a9b7a3b7a8b697b6b986b386a386))).map Grid.toRows)
private def box12268_5_gram31_run0 : Option (Grid 12) := box12268_5_gram31_run0Rows.map Grid.ofRows
private theorem box12268_5_gram31_run0_eq : (box12268_5_gram27_right.bind (run row12268Orientation.signs 21 0x312021b9b197b1a491a4a1322130a986b286a28692863286826565b8a9b7a3b7a8b697b6b986b386a386)) = box12268_5_gram31_run0 := by decide +kernel

private theorem box12268_5_gram31_run : box12268_5_gram27_right.bind (run row12268Orientation.signs 21 0x312021b9b197b1a491a4a1322130a986b286a28692863286826565b8a9b7a3b7a8b697b6b986b386a386) = box12268_5_gram31_run0 :=
  box12268_5_gram31_run0_eq

def box12268_5_gram31 : Tree 12 := .close 21 0x312021b9b197b1a491a4a1322130a986b286a28692863286826565b8a9b7a3b7a8b697b6b986b386a386
private theorem box12268_5_gram31_checked : box12268_5_gram31.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box12268_5_gram31_run (by decide +kernel)

def box12268_5_gram27 : Tree 12 := .split 3 0x63b7a7b6b386 6 8 (-54049981301891) box12268_5_gram28 box12268_5_gram31
private theorem box12268_5_gram27_checked : box12268_5_gram27.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box12268_5_gram27_run box12268_5_gram27_left_eq box12268_5_gram27_right_eq box12268_5_gram28_checked box12268_5_gram31_checked

private def box12268_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram26_right.bind (run row12268Orientation.signs 4 0x65b8a9b7a7b672b6))).map Grid.toRows)
private def box12268_5_gram32_run0 : Option (Grid 12) := box12268_5_gram32_run0Rows.map Grid.ofRows
private theorem box12268_5_gram32_run0_eq : (box12268_5_gram26_right.bind (run row12268Orientation.signs 4 0x65b8a9b7a7b672b6)) = box12268_5_gram32_run0 := by decide +kernel

private theorem box12268_5_gram32_run : box12268_5_gram26_right.bind (run row12268Orientation.signs 4 0x65b8a9b7a7b672b6) = box12268_5_gram32_run0 :=
  box12268_5_gram32_run0_eq

private def box12268_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram32_run0 0 0 6 8 (-54049981301891) false).map Grid.toRows)
private def box12268_5_gram32_left : Option (Grid 12) := box12268_5_gram32_leftRows.map Grid.ofRows
private theorem box12268_5_gram32_left_eq : splitChild? row12268Orientation.signs box12268_5_gram32_run0 0 0 6 8 (-54049981301891) false = box12268_5_gram32_left := by decide +kernel

private def box12268_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram32_run0 0 0 6 8 (-54049981301891) true).map Grid.toRows)
private def box12268_5_gram32_right : Option (Grid 12) := box12268_5_gram32_rightRows.map Grid.ofRows
private theorem box12268_5_gram32_right_eq : splitChild? row12268Orientation.signs box12268_5_gram32_run0 0 0 6 8 (-54049981301891) true = box12268_5_gram32_right := by decide +kernel

private def box12268_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram32_left.bind (run row12268Orientation.signs 21 0x91a491a2a1322130321032a8219797a67296a986a2869286826591a4a19465b8a3b7a9b6a8b6b986b386))).map Grid.toRows)
private def box12268_5_gram33_run0 : Option (Grid 12) := box12268_5_gram33_run0Rows.map Grid.ofRows
private theorem box12268_5_gram33_run0_eq : (box12268_5_gram32_left.bind (run row12268Orientation.signs 21 0x91a491a2a1322130321032a8219797a67296a986a2869286826591a4a19465b8a3b7a9b6a8b6b986b386)) = box12268_5_gram33_run0 := by decide +kernel

private theorem box12268_5_gram33_run : box12268_5_gram32_left.bind (run row12268Orientation.signs 21 0x91a491a2a1322130321032a8219797a67296a986a2869286826591a4a19465b8a3b7a9b6a8b6b986b386) = box12268_5_gram33_run0 :=
  box12268_5_gram33_run0_eq

def box12268_5_gram33 : Tree 12 := .close 21 0x91a491a2a1322130321032a8219797a67296a986a2869286826591a4a19465b8a3b7a9b6a8b6b986b386
private theorem box12268_5_gram33_checked : box12268_5_gram33.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box12268_5_gram33_run (by decide +kernel)

private def box12268_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram32_right.bind (run row12268Orientation.signs 20 0xa210a086a076a19460829172213032a8a9b67296a2869286a375826565b8a9b7a3b7a8b6b986a586))).map Grid.toRows)
private def box12268_5_gram34_run0 : Option (Grid 12) := box12268_5_gram34_run0Rows.map Grid.ofRows
private theorem box12268_5_gram34_run0_eq : (box12268_5_gram32_right.bind (run row12268Orientation.signs 20 0xa210a086a076a19460829172213032a8a9b67296a2869286a375826565b8a9b7a3b7a8b6b986a586)) = box12268_5_gram34_run0 := by decide +kernel

private theorem box12268_5_gram34_run : box12268_5_gram32_right.bind (run row12268Orientation.signs 20 0xa210a086a076a19460829172213032a8a9b67296a2869286a375826565b8a9b7a3b7a8b6b986a586) = box12268_5_gram34_run0 :=
  box12268_5_gram34_run0_eq

def box12268_5_gram34 : Tree 12 := .close 20 0xa210a086a076a19460829172213032a8a9b67296a2869286a375826565b8a9b7a3b7a8b6b986a586
private theorem box12268_5_gram34_checked : box12268_5_gram34.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box12268_5_gram34_run (by decide +kernel)

def box12268_5_gram32 : Tree 12 := .split 4 0x65b8a9b7a7b672b6 6 8 (-54049981301891) box12268_5_gram33 box12268_5_gram34
private theorem box12268_5_gram32_checked : box12268_5_gram32.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box12268_5_gram32_run box12268_5_gram32_left_eq box12268_5_gram32_right_eq box12268_5_gram33_checked box12268_5_gram34_checked

def box12268_5_gram26 : Tree 12 := .split 0 0x0 6 11 (-89116408366095) box12268_5_gram27 box12268_5_gram32
private theorem box12268_5_gram26_checked : box12268_5_gram26.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box12268_5_gram26_run box12268_5_gram26_left_eq box12268_5_gram26_right_eq box12268_5_gram27_checked box12268_5_gram32_checked

private theorem box12268_5_gram35_run : box12268_5_gram25_right.bind (run row12268Orientation.signs 0 0x0) = box12268_5_gram25_right :=
  run_from_zero row12268Orientation.signs 0 box12268_5_gram25_right

private def box12268_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram25_right 0 0 6 11 (-89116408366095) false).map Grid.toRows)
private def box12268_5_gram35_left : Option (Grid 12) := box12268_5_gram35_leftRows.map Grid.ofRows
private theorem box12268_5_gram35_left_eq : splitChild? row12268Orientation.signs box12268_5_gram25_right 0 0 6 11 (-89116408366095) false = box12268_5_gram35_left := by decide +kernel

private def box12268_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram25_right 0 0 6 11 (-89116408366095) true).map Grid.toRows)
private def box12268_5_gram35_right : Option (Grid 12) := box12268_5_gram35_rightRows.map Grid.ofRows
private theorem box12268_5_gram35_right_eq : splitChild? row12268Orientation.signs box12268_5_gram25_right 0 0 6 11 (-89116408366095) true = box12268_5_gram35_right := by decide +kernel

private def box12268_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram35_left.bind (run row12268Orientation.signs 5 0x65b863b7a7b672b6b386))).map Grid.toRows)
private def box12268_5_gram36_run0 : Option (Grid 12) := box12268_5_gram36_run0Rows.map Grid.ofRows
private theorem box12268_5_gram36_run0_eq : (box12268_5_gram35_left.bind (run row12268Orientation.signs 5 0x65b863b7a7b672b6b386)) = box12268_5_gram36_run0 := by decide +kernel

private theorem box12268_5_gram36_run : box12268_5_gram35_left.bind (run row12268Orientation.signs 5 0x65b863b7a7b672b6b386) = box12268_5_gram36_run0 :=
  box12268_5_gram36_run0_eq

private def box12268_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram36_run0 0 0 6 8 (-30672363259088) false).map Grid.toRows)
private def box12268_5_gram36_left : Option (Grid 12) := box12268_5_gram36_leftRows.map Grid.ofRows
private theorem box12268_5_gram36_left_eq : splitChild? row12268Orientation.signs box12268_5_gram36_run0 0 0 6 8 (-30672363259088) false = box12268_5_gram36_left := by decide +kernel

private def box12268_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram36_run0 0 0 6 8 (-30672363259088) true).map Grid.toRows)
private def box12268_5_gram36_right : Option (Grid 12) := box12268_5_gram36_rightRows.map Grid.ofRows
private theorem box12268_5_gram36_right_eq : splitChild? row12268Orientation.signs box12268_5_gram36_run0 0 0 6 8 (-30672363259088) true = box12268_5_gram36_right := by decide +kernel

private def box12268_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram36_left.bind (run row12268Orientation.signs 32 0x61bab1a6b186a176a194619491b281a2b1929271613021303210b197b186b1a491a461a481a26052a142a13242a021303210a0865086a07660822130a3b74296b386b286a28692863286826564b965b8a9b763b7a8b6b986b386a386))).map Grid.toRows)
private def box12268_5_gram37_run0 : Option (Grid 12) := box12268_5_gram37_run0Rows.map Grid.ofRows
private theorem box12268_5_gram37_run0_eq : (box12268_5_gram36_left.bind (run row12268Orientation.signs 32 0x61bab1a6b186a176a194619491b281a2b1929271613021303210b197b186b1a491a461a481a26052a142a13242a021303210a0865086a07660822130a3b74296b386b286a28692863286826564b965b8a9b763b7a8b6b986b386a386)) = box12268_5_gram37_run0 := by decide +kernel

private def box12268_5_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram37_run0.bind (run row12268Orientation.signs 14 0x61bab1a6b186a176a194619491b281a2b1929271613021303210b197))).map Grid.toRows)
private def box12268_5_gram37_run32 : Option (Grid 12) := box12268_5_gram37_run32Rows.map Grid.ofRows
private theorem box12268_5_gram37_run32_eq : (box12268_5_gram37_run0.bind (run row12268Orientation.signs 14 0x61bab1a6b186a176a194619491b281a2b1929271613021303210b197)) = box12268_5_gram37_run32 := by decide +kernel

private theorem box12268_5_gram37_run : box12268_5_gram36_left.bind (run row12268Orientation.signs 46 0x61bab1a6b186a176a194619491b281a2b1929271613021303210b197b186b1a491a461a481a26052a142a13242a021303210a0865086a07660822130a3b74296b386b286a28692863286826564b965b8a9b763b7a8b6b986b386a386) = box12268_5_gram37_run32 :=
  run_from_eq row12268Orientation.signs 32 14 0x61bab1a6b186a176a194619491b281a2b1929271613021303210b197b186b1a491a461a481a26052a142a13242a021303210a0865086a07660822130a3b74296b386b286a28692863286826564b965b8a9b763b7a8b6b986b386a386 box12268_5_gram37_run0_eq (box12268_5_gram37_run32_eq)

def box12268_5_gram37 : Tree 12 := .close 46 0x61bab1a6b186a176a194619491b281a2b1929271613021303210b197b186b1a491a461a481a26052a142a13242a021303210a0865086a07660822130a3b74296b386b286a28692863286826564b965b8a9b763b7a8b6b986b386a386
private theorem box12268_5_gram37_checked : box12268_5_gram37.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram36_left = true :=
  Tree.checkToFrom_close_eq box12268_5_gram37_run (by decide +kernel)

private def box12268_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram36_right.bind (run row12268Orientation.signs 32 0x321032a8219691a4619491b2b1929271a32161302130a120321032a8b19891a481a2a3212130a120321032a8b197a08691a46052a3212130321032a8a3212130321032a8a3b7a3212130a1203210a38632862130b120321063b7b3863286b086a086508660822130b0a863b7a986b386b286a28692863286a086a07682656082605264b965b863b7a8b6b986b38650868265))).map Grid.toRows)
private def box12268_5_gram38_run0 : Option (Grid 12) := box12268_5_gram38_run0Rows.map Grid.ofRows
private theorem box12268_5_gram38_run0_eq : (box12268_5_gram36_right.bind (run row12268Orientation.signs 32 0x321032a8219691a4619491b2b1929271a32161302130a120321032a8b19891a481a2a3212130a120321032a8b197a08691a46052a3212130321032a8a3212130321032a8a3b7a3212130a1203210a38632862130b120321063b7b3863286b086a086508660822130b0a863b7a986b386b286a28692863286a086a07682656082605264b965b863b7a8b6b986b38650868265)) = box12268_5_gram38_run0 := by decide +kernel

private def box12268_5_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram38_run0.bind (run row12268Orientation.signs 32 0x321032a8219691a4619491b2b1929271a32161302130a120321032a8b19891a481a2a3212130a120321032a8b197a08691a46052a3212130321032a8a3212130321032a8a3b7a3212130a1203210a3863286))).map Grid.toRows)
private def box12268_5_gram38_run32 : Option (Grid 12) := box12268_5_gram38_run32Rows.map Grid.ofRows
private theorem box12268_5_gram38_run32_eq : (box12268_5_gram38_run0.bind (run row12268Orientation.signs 32 0x321032a8219691a4619491b2b1929271a32161302130a120321032a8b19891a481a2a3212130a120321032a8b197a08691a46052a3212130321032a8a3212130321032a8a3b7a3212130a1203210a3863286)) = box12268_5_gram38_run32 := by decide +kernel

private def box12268_5_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram38_run32.bind (run row12268Orientation.signs 9 0x321032a8219691a4619491b2b1929271a321))).map Grid.toRows)
private def box12268_5_gram38_run64 : Option (Grid 12) := box12268_5_gram38_run64Rows.map Grid.ofRows
private theorem box12268_5_gram38_run64_eq : (box12268_5_gram38_run32.bind (run row12268Orientation.signs 9 0x321032a8219691a4619491b2b1929271a321)) = box12268_5_gram38_run64 := by decide +kernel

private theorem box12268_5_gram38_run : box12268_5_gram36_right.bind (run row12268Orientation.signs 73 0x321032a8219691a4619491b2b1929271a32161302130a120321032a8b19891a481a2a3212130a120321032a8b197a08691a46052a3212130321032a8a3212130321032a8a3b7a3212130a1203210a38632862130b120321063b7b3863286b086a086508660822130b0a863b7a986b386b286a28692863286a086a07682656082605264b965b863b7a8b6b986b38650868265) = box12268_5_gram38_run64 :=
  run_from_eq row12268Orientation.signs 32 41 0x321032a8219691a4619491b2b1929271a32161302130a120321032a8b19891a481a2a3212130a120321032a8b197a08691a46052a3212130321032a8a3212130321032a8a3b7a3212130a1203210a38632862130b120321063b7b3863286b086a086508660822130b0a863b7a986b386b286a28692863286a086a07682656082605264b965b863b7a8b6b986b38650868265 box12268_5_gram38_run0_eq (run_from_eq row12268Orientation.signs 32 9 0x321032a8219691a4619491b2b1929271a32161302130a120321032a8b19891a481a2a3212130a120321032a8b197a08691a46052a3212130321032a8a3212130321032a8a3b7a3212130a1203210a3863286 box12268_5_gram38_run32_eq (box12268_5_gram38_run64_eq))

def box12268_5_gram38 : Tree 12 := .close 73 0x321032a8219691a4619491b2b1929271a32161302130a120321032a8b19891a481a2a3212130a120321032a8b197a08691a46052a3212130321032a8a3212130321032a8a3b7a3212130a1203210a38632862130b120321063b7b3863286b086a086508660822130b0a863b7a986b386b286a28692863286a086a07682656082605264b965b863b7a8b6b986b38650868265
private theorem box12268_5_gram38_checked : box12268_5_gram38.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram36_right = true :=
  Tree.checkToFrom_close_eq box12268_5_gram38_run (by decide +kernel)

def box12268_5_gram36 : Tree 12 := .split 5 0x65b863b7a7b672b6b386 6 8 (-30672363259088) box12268_5_gram37 box12268_5_gram38
private theorem box12268_5_gram36_checked : box12268_5_gram36.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram35_left = true :=
  Tree.checkToFrom_split_eq box12268_5_gram36_run box12268_5_gram36_left_eq box12268_5_gram36_right_eq box12268_5_gram37_checked box12268_5_gram38_checked

private def box12268_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram35_right.bind (run row12268Orientation.signs 9 0x32a8a375a586a286826565b8a9b7a3b7a7b6))).map Grid.toRows)
private def box12268_5_gram39_run0 : Option (Grid 12) := box12268_5_gram39_run0Rows.map Grid.ofRows
private theorem box12268_5_gram39_run0_eq : (box12268_5_gram35_right.bind (run row12268Orientation.signs 9 0x32a8a375a586a286826565b8a9b7a3b7a7b6)) = box12268_5_gram39_run0 := by decide +kernel

private theorem box12268_5_gram39_run : box12268_5_gram35_right.bind (run row12268Orientation.signs 9 0x32a8a375a586a286826565b8a9b7a3b7a7b6) = box12268_5_gram39_run0 :=
  box12268_5_gram39_run0_eq

private def box12268_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram39_run0 0 0 6 8 (-30672363259088) false).map Grid.toRows)
private def box12268_5_gram39_left : Option (Grid 12) := box12268_5_gram39_leftRows.map Grid.ofRows
private theorem box12268_5_gram39_left_eq : splitChild? row12268Orientation.signs box12268_5_gram39_run0 0 0 6 8 (-30672363259088) false = box12268_5_gram39_left := by decide +kernel

private def box12268_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram39_run0 0 0 6 8 (-30672363259088) true).map Grid.toRows)
private def box12268_5_gram39_right : Option (Grid 12) := box12268_5_gram39_rightRows.map Grid.ofRows
private theorem box12268_5_gram39_right_eq : splitChild? row12268Orientation.signs box12268_5_gram39_run0 0 0 6 8 (-30672363259088) true = box12268_5_gram39_right := by decide +kernel

private def box12268_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram39_left.bind (run row12268Orientation.signs 32 0xa17661a4a19491a26152a142513242a02130a120321032a851974296a2869286a086a375826591a460522130a120512064b965b832a8a8b6b986a986a5869586a0865086a076826560822130))).map Grid.toRows)
private def box12268_5_gram40_run0 : Option (Grid 12) := box12268_5_gram40_run0Rows.map Grid.ofRows
private theorem box12268_5_gram40_run0_eq : (box12268_5_gram39_left.bind (run row12268Orientation.signs 32 0xa17661a4a19491a26152a142513242a02130a120321032a851974296a2869286a086a375826591a460522130a120512064b965b832a8a8b6b986a986a5869586a0865086a076826560822130)) = box12268_5_gram40_run0 := by decide +kernel

private def box12268_5_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram40_run0.bind (run row12268Orientation.signs 6 0xa17661a4a19491a26152a142))).map Grid.toRows)
private def box12268_5_gram40_run32 : Option (Grid 12) := box12268_5_gram40_run32Rows.map Grid.ofRows
private theorem box12268_5_gram40_run32_eq : (box12268_5_gram40_run0.bind (run row12268Orientation.signs 6 0xa17661a4a19491a26152a142)) = box12268_5_gram40_run32 := by decide +kernel

private theorem box12268_5_gram40_run : box12268_5_gram39_left.bind (run row12268Orientation.signs 38 0xa17661a4a19491a26152a142513242a02130a120321032a851974296a2869286a086a375826591a460522130a120512064b965b832a8a8b6b986a986a5869586a0865086a076826560822130) = box12268_5_gram40_run32 :=
  run_from_eq row12268Orientation.signs 32 6 0xa17661a4a19491a26152a142513242a02130a120321032a851974296a2869286a086a375826591a460522130a120512064b965b832a8a8b6b986a986a5869586a0865086a076826560822130 box12268_5_gram40_run0_eq (box12268_5_gram40_run32_eq)

def box12268_5_gram40 : Tree 12 := .close 38 0xa17661a4a19491a26152a142513242a02130a120321032a851974296a2869286a086a375826591a460522130a120512064b965b832a8a8b6b986a986a5869586a0865086a076826560822130
private theorem box12268_5_gram40_checked : box12268_5_gram40.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram39_left = true :=
  Tree.checkToFrom_close_eq box12268_5_gram40_run (by decide +kernel)

private def box12268_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram39_right.bind (run row12268Orientation.signs 32 0x51a251828162a1526152a1425132429192712130321032a861b7b197519772b697a64296a586b286a2869286a3758265b1a491a42130a120512064a965b832a8a9b6a8b6b986a986a586a286a0865086a07660822130))).map Grid.toRows)
private def box12268_5_gram41_run0 : Option (Grid 12) := box12268_5_gram41_run0Rows.map Grid.ofRows
private theorem box12268_5_gram41_run0_eq : (box12268_5_gram39_right.bind (run row12268Orientation.signs 32 0x51a251828162a1526152a1425132429192712130321032a861b7b197519772b697a64296a586b286a2869286a3758265b1a491a42130a120512064a965b832a8a9b6a8b6b986a986a586a286a0865086a07660822130)) = box12268_5_gram41_run0 := by decide +kernel

private def box12268_5_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram41_run0.bind (run row12268Orientation.signs 11 0x51a251828162a1526152a14251324291927121303210))).map Grid.toRows)
private def box12268_5_gram41_run32 : Option (Grid 12) := box12268_5_gram41_run32Rows.map Grid.ofRows
private theorem box12268_5_gram41_run32_eq : (box12268_5_gram41_run0.bind (run row12268Orientation.signs 11 0x51a251828162a1526152a14251324291927121303210)) = box12268_5_gram41_run32 := by decide +kernel

private theorem box12268_5_gram41_run : box12268_5_gram39_right.bind (run row12268Orientation.signs 43 0x51a251828162a1526152a1425132429192712130321032a861b7b197519772b697a64296a586b286a2869286a3758265b1a491a42130a120512064a965b832a8a9b6a8b6b986a986a586a286a0865086a07660822130) = box12268_5_gram41_run32 :=
  run_from_eq row12268Orientation.signs 32 11 0x51a251828162a1526152a1425132429192712130321032a861b7b197519772b697a64296a586b286a2869286a3758265b1a491a42130a120512064a965b832a8a9b6a8b6b986a986a586a286a0865086a07660822130 box12268_5_gram41_run0_eq (box12268_5_gram41_run32_eq)

def box12268_5_gram41 : Tree 12 := .close 43 0x51a251828162a1526152a1425132429192712130321032a861b7b197519772b697a64296a586b286a2869286a3758265b1a491a42130a120512064a965b832a8a9b6a8b6b986a986a586a286a0865086a07660822130
private theorem box12268_5_gram41_checked : box12268_5_gram41.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram39_right = true :=
  Tree.checkToFrom_close_eq box12268_5_gram41_run (by decide +kernel)

def box12268_5_gram39 : Tree 12 := .split 9 0x32a8a375a586a286826565b8a9b7a3b7a7b6 6 8 (-30672363259088) box12268_5_gram40 box12268_5_gram41
private theorem box12268_5_gram39_checked : box12268_5_gram39.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram35_right = true :=
  Tree.checkToFrom_split_eq box12268_5_gram39_run box12268_5_gram39_left_eq box12268_5_gram39_right_eq box12268_5_gram40_checked box12268_5_gram41_checked

def box12268_5_gram35 : Tree 12 := .split 0 0x0 6 11 (-89116408366095) box12268_5_gram36 box12268_5_gram39
private theorem box12268_5_gram35_checked : box12268_5_gram35.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box12268_5_gram35_run box12268_5_gram35_left_eq box12268_5_gram35_right_eq box12268_5_gram36_checked box12268_5_gram39_checked

def box12268_5_gram25 : Tree 12 := .split 0 0x0 6 8 (-42361172280489) box12268_5_gram26 box12268_5_gram35
private theorem box12268_5_gram25_checked : box12268_5_gram25.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram24_left = true :=
  Tree.checkToFrom_split_eq box12268_5_gram25_run box12268_5_gram25_left_eq box12268_5_gram25_right_eq box12268_5_gram26_checked box12268_5_gram35_checked

private def box12268_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram24_right.bind (run row12268Orientation.signs 32 0x321032a8219792b672b6b296a296b28591a482a3a13292712130321032a8a296a375826591a4a13292712130321032a865a7a9b6a7b6a5b672b697a6a375826591a4213032a8b6a765a7a9b6a7b6a5b6a3758265b6a765a7a7b6a5b6b6a7a7b665b8a9b7b6a7a7b6))).map Grid.toRows)
private def box12268_5_gram42_run0 : Option (Grid 12) := box12268_5_gram42_run0Rows.map Grid.ofRows
private theorem box12268_5_gram42_run0_eq : (box12268_5_gram24_right.bind (run row12268Orientation.signs 32 0x321032a8219792b672b6b296a296b28591a482a3a13292712130321032a8a296a375826591a4a13292712130321032a865a7a9b6a7b6a5b672b697a6a375826591a4213032a8b6a765a7a9b6a7b6a5b6a3758265b6a765a7a7b6a5b6b6a7a7b665b8a9b7b6a7a7b6)) = box12268_5_gram42_run0 := by decide +kernel

private def box12268_5_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram42_run0.bind (run row12268Orientation.signs 20 0x321032a8219792b672b6b296a296b28591a482a3a13292712130321032a8a296a375826591a4a132))).map Grid.toRows)
private def box12268_5_gram42_run32 : Option (Grid 12) := box12268_5_gram42_run32Rows.map Grid.ofRows
private theorem box12268_5_gram42_run32_eq : (box12268_5_gram42_run0.bind (run row12268Orientation.signs 20 0x321032a8219792b672b6b296a296b28591a482a3a13292712130321032a8a296a375826591a4a132)) = box12268_5_gram42_run32 := by decide +kernel

private theorem box12268_5_gram42_run : box12268_5_gram24_right.bind (run row12268Orientation.signs 52 0x321032a8219792b672b6b296a296b28591a482a3a13292712130321032a8a296a375826591a4a13292712130321032a865a7a9b6a7b6a5b672b697a6a375826591a4213032a8b6a765a7a9b6a7b6a5b6a3758265b6a765a7a7b6a5b6b6a7a7b665b8a9b7b6a7a7b6) = box12268_5_gram42_run32 :=
  run_from_eq row12268Orientation.signs 32 20 0x321032a8219792b672b6b296a296b28591a482a3a13292712130321032a8a296a375826591a4a13292712130321032a865a7a9b6a7b6a5b672b697a6a375826591a4213032a8b6a765a7a9b6a7b6a5b6a3758265b6a765a7a7b6a5b6b6a7a7b665b8a9b7b6a7a7b6 box12268_5_gram42_run0_eq (box12268_5_gram42_run32_eq)

def box12268_5_gram42 : Tree 12 := .close 52 0x321032a8219792b672b6b296a296b28591a482a3a13292712130321032a8a296a375826591a4a13292712130321032a865a7a9b6a7b6a5b672b697a6a375826591a4213032a8b6a765a7a9b6a7b6a5b6a3758265b6a765a7a7b6a5b6b6a7a7b665b8a9b7b6a7a7b6
private theorem box12268_5_gram42_checked : box12268_5_gram42.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box12268_5_gram42_run (by decide +kernel)

def box12268_5_gram24 : Tree 12 := .split 0 0x0 6 11 (-65738790323292) box12268_5_gram25 box12268_5_gram42
private theorem box12268_5_gram24_checked : box12268_5_gram24.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box12268_5_gram24_run box12268_5_gram24_left_eq box12268_5_gram24_right_eq box12268_5_gram25_checked box12268_5_gram42_checked

def box12268_5_gram14 : Tree 12 := .split 0 0x0 6 8 (-65738790323292) box12268_5_gram15 box12268_5_gram24
theorem box12268_5_gram14_checked : box12268_5_gram14.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box12268_5_gram14_run box12268_5_gram14_left_eq box12268_5_gram14_right_eq box12268_5_gram15_checked box12268_5_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
