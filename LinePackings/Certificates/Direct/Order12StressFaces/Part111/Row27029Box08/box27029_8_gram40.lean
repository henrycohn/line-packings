module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box08.Bounds

/-! # Gram checks for row 27029 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27029_8_gram40_run : box27029_8_gram38_right.bind (run row27029Orientation.signs 0 0x0) = box27029_8_gram38_right :=
  run_from_zero row27029Orientation.signs 0 box27029_8_gram38_right

private def box27029_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram38_right 0 0 1 11 (163550123203260) false).map Grid.toRows)
private def box27029_8_gram40_left : Option (Grid 12) := box27029_8_gram40_leftRows.map Grid.ofRows
private theorem box27029_8_gram40_left_eq : splitChild? row27029Orientation.signs box27029_8_gram38_right 0 0 1 11 (163550123203260) false = box27029_8_gram40_left := by decide +kernel

private def box27029_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram38_right 0 0 1 11 (163550123203260) true).map Grid.toRows)
private def box27029_8_gram40_right : Option (Grid 12) := box27029_8_gram40_rightRows.map Grid.ofRows
private theorem box27029_8_gram40_right_eq : splitChild? row27029Orientation.signs box27029_8_gram38_right 0 0 1 11 (163550123203260) true = box27029_8_gram40_right := by decide +kernel

private def box27029_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram40_left.bind (run row27029Orientation.signs 2 0x71b5b051))).map Grid.toRows)
private def box27029_8_gram41_run0 : Option (Grid 12) := box27029_8_gram41_run0Rows.map Grid.ofRows
private theorem box27029_8_gram41_run0_eq : (box27029_8_gram40_left.bind (run row27029Orientation.signs 2 0x71b5b051)) = box27029_8_gram41_run0 := by decide +kernel

private theorem box27029_8_gram41_run : box27029_8_gram40_left.bind (run row27029Orientation.signs 2 0x71b5b051) = box27029_8_gram41_run0 :=
  box27029_8_gram41_run0_eq

private def box27029_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram41_run0 0 0 3 11 (-49809043326639) false).map Grid.toRows)
private def box27029_8_gram41_left : Option (Grid 12) := box27029_8_gram41_leftRows.map Grid.ofRows
private theorem box27029_8_gram41_left_eq : splitChild? row27029Orientation.signs box27029_8_gram41_run0 0 0 3 11 (-49809043326639) false = box27029_8_gram41_left := by decide +kernel

private def box27029_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram41_run0 0 0 3 11 (-49809043326639) true).map Grid.toRows)
private def box27029_8_gram41_right : Option (Grid 12) := box27029_8_gram41_rightRows.map Grid.ofRows
private theorem box27029_8_gram41_right_eq : splitChild? row27029Orientation.signs box27029_8_gram41_run0 0 0 3 11 (-49809043326639) true = box27029_8_gram41_right := by decide +kernel

private def box27029_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram41_left.bind (run row27029Orientation.signs 4 0xa053a3b873b8a3b5))).map Grid.toRows)
private def box27029_8_gram42_run0 : Option (Grid 12) := box27029_8_gram42_run0Rows.map Grid.ofRows
private theorem box27029_8_gram42_run0_eq : (box27029_8_gram41_left.bind (run row27029Orientation.signs 4 0xa053a3b873b8a3b5)) = box27029_8_gram42_run0 := by decide +kernel

private theorem box27029_8_gram42_run : box27029_8_gram41_left.bind (run row27029Orientation.signs 4 0xa053a3b873b8a3b5) = box27029_8_gram42_run0 :=
  box27029_8_gram42_run0_eq

private def box27029_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram42_run0 0 0 1 11 (141768781654436) false).map Grid.toRows)
private def box27029_8_gram42_left : Option (Grid 12) := box27029_8_gram42_leftRows.map Grid.ofRows
private theorem box27029_8_gram42_left_eq : splitChild? row27029Orientation.signs box27029_8_gram42_run0 0 0 1 11 (141768781654436) false = box27029_8_gram42_left := by decide +kernel

private def box27029_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram42_run0 0 0 1 11 (141768781654436) true).map Grid.toRows)
private def box27029_8_gram42_right : Option (Grid 12) := box27029_8_gram42_rightRows.map Grid.ofRows
private theorem box27029_8_gram42_right_eq : splitChild? row27029Orientation.signs box27029_8_gram42_run0 0 0 1 11 (141768781654436) true = box27029_8_gram42_right := by decide +kernel

private def box27029_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram42_left.bind (run row27029Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box27029_8_gram43_run0 : Option (Grid 12) := box27029_8_gram43_run0Rows.map Grid.ofRows
private theorem box27029_8_gram43_run0_eq : (box27029_8_gram42_left.bind (run row27029Orientation.signs 1 0xa1b5)) = box27029_8_gram43_run0 := by decide +kernel

private theorem box27029_8_gram43_run : box27029_8_gram42_left.bind (run row27029Orientation.signs 1 0xa1b5) = box27029_8_gram43_run0 :=
  box27029_8_gram43_run0_eq

private def box27029_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram43_run0 0 0 3 11 (-63598047790913) false).map Grid.toRows)
private def box27029_8_gram43_left : Option (Grid 12) := box27029_8_gram43_leftRows.map Grid.ofRows
private theorem box27029_8_gram43_left_eq : splitChild? row27029Orientation.signs box27029_8_gram43_run0 0 0 3 11 (-63598047790913) false = box27029_8_gram43_left := by decide +kernel

private def box27029_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram43_run0 0 0 3 11 (-63598047790913) true).map Grid.toRows)
private def box27029_8_gram43_right : Option (Grid 12) := box27029_8_gram43_rightRows.map Grid.ofRows
private theorem box27029_8_gram43_right_eq : splitChild? row27029Orientation.signs box27029_8_gram43_run0 0 0 3 11 (-63598047790913) true = box27029_8_gram43_right := by decide +kernel

private def box27029_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram43_left.bind (run row27029Orientation.signs 14 0xa4b3a341a4b3a341a4b3b451a4b05410a05350b1a051a3b8b043b431))).map Grid.toRows)
private def box27029_8_gram44_run0 : Option (Grid 12) := box27029_8_gram44_run0Rows.map Grid.ofRows
private theorem box27029_8_gram44_run0_eq : (box27029_8_gram43_left.bind (run row27029Orientation.signs 14 0xa4b3a341a4b3a341a4b3b451a4b05410a05350b1a051a3b8b043b431)) = box27029_8_gram44_run0 := by decide +kernel

private theorem box27029_8_gram44_run : box27029_8_gram43_left.bind (run row27029Orientation.signs 14 0xa4b3a341a4b3a341a4b3b451a4b05410a05350b1a051a3b8b043b431) = box27029_8_gram44_run0 :=
  box27029_8_gram44_run0_eq

private def box27029_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram44_run0 0 0 1 11 (130878110880024) false).map Grid.toRows)
private def box27029_8_gram44_left : Option (Grid 12) := box27029_8_gram44_leftRows.map Grid.ofRows
private theorem box27029_8_gram44_left_eq : splitChild? row27029Orientation.signs box27029_8_gram44_run0 0 0 1 11 (130878110880024) false = box27029_8_gram44_left := by decide +kernel

private def box27029_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram44_run0 0 0 1 11 (130878110880024) true).map Grid.toRows)
private def box27029_8_gram44_right : Option (Grid 12) := box27029_8_gram44_rightRows.map Grid.ofRows
private theorem box27029_8_gram44_right_eq : splitChild? row27029Orientation.signs box27029_8_gram44_run0 0 0 1 11 (130878110880024) true = box27029_8_gram44_right := by decide +kernel

private def box27029_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram44_left.bind (run row27029Orientation.signs 6 0x73b873b5b7a5ba43b451b431))).map Grid.toRows)
private def box27029_8_gram45_run0 : Option (Grid 12) := box27029_8_gram45_run0Rows.map Grid.ofRows
private theorem box27029_8_gram45_run0_eq : (box27029_8_gram44_left.bind (run row27029Orientation.signs 6 0x73b873b5b7a5ba43b451b431)) = box27029_8_gram45_run0 := by decide +kernel

private theorem box27029_8_gram45_run : box27029_8_gram44_left.bind (run row27029Orientation.signs 6 0x73b873b5b7a5ba43b451b431) = box27029_8_gram45_run0 :=
  box27029_8_gram45_run0_eq

def box27029_8_gram45 : Tree 12 := .close 6 0x73b873b5b7a5ba43b451b431
private theorem box27029_8_gram45_checked : box27029_8_gram45.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram44_left = true :=
  Tree.checkToFrom_close_eq box27029_8_gram45_run (by decide +kernel)

private def box27029_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram44_right.bind (run row27029Orientation.signs 8 0xba43b45154b0a3b4a4b3b451a341b431))).map Grid.toRows)
private def box27029_8_gram46_run0 : Option (Grid 12) := box27029_8_gram46_run0Rows.map Grid.ofRows
private theorem box27029_8_gram46_run0_eq : (box27029_8_gram44_right.bind (run row27029Orientation.signs 8 0xba43b45154b0a3b4a4b3b451a341b431)) = box27029_8_gram46_run0 := by decide +kernel

private theorem box27029_8_gram46_run : box27029_8_gram44_right.bind (run row27029Orientation.signs 8 0xba43b45154b0a3b4a4b3b451a341b431) = box27029_8_gram46_run0 :=
  box27029_8_gram46_run0_eq

def box27029_8_gram46 : Tree 12 := .close 8 0xba43b45154b0a3b4a4b3b451a341b431
private theorem box27029_8_gram46_checked : box27029_8_gram46.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box27029_8_gram46_run (by decide +kernel)

def box27029_8_gram44 : Tree 12 := .split 14 0xa4b3a341a4b3a341a4b3b451a4b05410a05350b1a051a3b8b043b431 1 11 (130878110880024) box27029_8_gram45 box27029_8_gram46
private theorem box27029_8_gram44_checked : box27029_8_gram44.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram43_left = true :=
  Tree.checkToFrom_split_eq box27029_8_gram44_run box27029_8_gram44_left_eq box27029_8_gram44_right_eq box27029_8_gram45_checked box27029_8_gram46_checked

private def box27029_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram43_right.bind (run row27029Orientation.signs 8 0xb451541050b1b05350b1a3b8b043b431))).map Grid.toRows)
private def box27029_8_gram47_run0 : Option (Grid 12) := box27029_8_gram47_run0Rows.map Grid.ofRows
private theorem box27029_8_gram47_run0_eq : (box27029_8_gram43_right.bind (run row27029Orientation.signs 8 0xb451541050b1b05350b1a3b8b043b431)) = box27029_8_gram47_run0 := by decide +kernel

private theorem box27029_8_gram47_run : box27029_8_gram43_right.bind (run row27029Orientation.signs 8 0xb451541050b1b05350b1a3b8b043b431) = box27029_8_gram47_run0 :=
  box27029_8_gram47_run0_eq

private def box27029_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram47_run0 0 0 1 11 (130878110880024) false).map Grid.toRows)
private def box27029_8_gram47_left : Option (Grid 12) := box27029_8_gram47_leftRows.map Grid.ofRows
private theorem box27029_8_gram47_left_eq : splitChild? row27029Orientation.signs box27029_8_gram47_run0 0 0 1 11 (130878110880024) false = box27029_8_gram47_left := by decide +kernel

private def box27029_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram47_run0 0 0 1 11 (130878110880024) true).map Grid.toRows)
private def box27029_8_gram47_right : Option (Grid 12) := box27029_8_gram47_rightRows.map Grid.ofRows
private theorem box27029_8_gram47_right_eq : splitChild? row27029Orientation.signs box27029_8_gram47_run0 0 0 1 11 (130878110880024) true = box27029_8_gram47_right := by decide +kernel

private def box27029_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram47_left.bind (run row27029Orientation.signs 32 0x40a990b660b4b9a490a4a4b3b4a3b0a3a053a043a072605270b19041704174ba64a9a3b852a7ba75a3b491a4a8b3a4b374b3a1b3b783ba53a25373a5a3b43250a4b884b353b150b1b431b031))).map Grid.toRows)
private def box27029_8_gram48_run0 : Option (Grid 12) := box27029_8_gram48_run0Rows.map Grid.ofRows
private theorem box27029_8_gram48_run0_eq : (box27029_8_gram47_left.bind (run row27029Orientation.signs 32 0x40a990b660b4b9a490a4a4b3b4a3b0a3a053a043a072605270b19041704174ba64a9a3b852a7ba75a3b491a4a8b3a4b374b3a1b3b783ba53a25373a5a3b43250a4b884b353b150b1b431b031)) = box27029_8_gram48_run0 := by decide +kernel

private def box27029_8_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram48_run0.bind (run row27029Orientation.signs 6 0x40a990b660b4b9a490a4a4b3))).map Grid.toRows)
private def box27029_8_gram48_run32 : Option (Grid 12) := box27029_8_gram48_run32Rows.map Grid.ofRows
private theorem box27029_8_gram48_run32_eq : (box27029_8_gram48_run0.bind (run row27029Orientation.signs 6 0x40a990b660b4b9a490a4a4b3)) = box27029_8_gram48_run32 := by decide +kernel

private theorem box27029_8_gram48_run : box27029_8_gram47_left.bind (run row27029Orientation.signs 38 0x40a990b660b4b9a490a4a4b3b4a3b0a3a053a043a072605270b19041704174ba64a9a3b852a7ba75a3b491a4a8b3a4b374b3a1b3b783ba53a25373a5a3b43250a4b884b353b150b1b431b031) = box27029_8_gram48_run32 :=
  run_from_eq row27029Orientation.signs 32 6 0x40a990b660b4b9a490a4a4b3b4a3b0a3a053a043a072605270b19041704174ba64a9a3b852a7ba75a3b491a4a8b3a4b374b3a1b3b783ba53a25373a5a3b43250a4b884b353b150b1b431b031 box27029_8_gram48_run0_eq (box27029_8_gram48_run32_eq)

def box27029_8_gram48 : Tree 12 := .close 38 0x40a990b660b4b9a490a4a4b3b4a3b0a3a053a043a072605270b19041704174ba64a9a3b852a7ba75a3b491a4a8b3a4b374b3a1b3b783ba53a25373a5a3b43250a4b884b353b150b1b431b031
private theorem box27029_8_gram48_checked : box27029_8_gram48.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram47_left = true :=
  Tree.checkToFrom_close_eq box27029_8_gram48_run (by decide +kernel)

private def box27029_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram47_right.bind (run row27029Orientation.signs 32 0x80a4a4b384b380a3a0438043a072b471704174baa3b8b7a874a5ba75a3b4a0b4a8b3a4b3ba83b783a253a0727481b4517031541073a5a3b4a25350b1a3417431325074b8a175a4b384b3b053b451a4b0541073b871b550b1b781b431b031))).map Grid.toRows)
private def box27029_8_gram49_run0 : Option (Grid 12) := box27029_8_gram49_run0Rows.map Grid.ofRows
private theorem box27029_8_gram49_run0_eq : (box27029_8_gram47_right.bind (run row27029Orientation.signs 32 0x80a4a4b384b380a3a0438043a072b471704174baa3b8b7a874a5ba75a3b4a0b4a8b3a4b3ba83b783a253a0727481b4517031541073a5a3b4a25350b1a3417431325074b8a175a4b384b3b053b451a4b0541073b871b550b1b781b431b031)) = box27029_8_gram49_run0 := by decide +kernel

private def box27029_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram49_run0.bind (run row27029Orientation.signs 15 0x80a4a4b384b380a3a0438043a072b471704174baa3b8b7a874a5ba75a3b4))).map Grid.toRows)
private def box27029_8_gram49_run32 : Option (Grid 12) := box27029_8_gram49_run32Rows.map Grid.ofRows
private theorem box27029_8_gram49_run32_eq : (box27029_8_gram49_run0.bind (run row27029Orientation.signs 15 0x80a4a4b384b380a3a0438043a072b471704174baa3b8b7a874a5ba75a3b4)) = box27029_8_gram49_run32 := by decide +kernel

private theorem box27029_8_gram49_run : box27029_8_gram47_right.bind (run row27029Orientation.signs 47 0x80a4a4b384b380a3a0438043a072b471704174baa3b8b7a874a5ba75a3b4a0b4a8b3a4b3ba83b783a253a0727481b4517031541073a5a3b4a25350b1a3417431325074b8a175a4b384b3b053b451a4b0541073b871b550b1b781b431b031) = box27029_8_gram49_run32 :=
  run_from_eq row27029Orientation.signs 32 15 0x80a4a4b384b380a3a0438043a072b471704174baa3b8b7a874a5ba75a3b4a0b4a8b3a4b3ba83b783a253a0727481b4517031541073a5a3b4a25350b1a3417431325074b8a175a4b384b3b053b451a4b0541073b871b550b1b781b431b031 box27029_8_gram49_run0_eq (box27029_8_gram49_run32_eq)

def box27029_8_gram49 : Tree 12 := .close 47 0x80a4a4b384b380a3a0438043a072b471704174baa3b8b7a874a5ba75a3b4a0b4a8b3a4b3ba83b783a253a0727481b4517031541073a5a3b4a25350b1a3417431325074b8a175a4b384b3b053b451a4b0541073b871b550b1b781b431b031
private theorem box27029_8_gram49_checked : box27029_8_gram49.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box27029_8_gram49_run (by decide +kernel)

def box27029_8_gram47 : Tree 12 := .split 8 0xb451541050b1b05350b1a3b8b043b431 1 11 (130878110880024) box27029_8_gram48 box27029_8_gram49
private theorem box27029_8_gram47_checked : box27029_8_gram47.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram43_right = true :=
  Tree.checkToFrom_split_eq box27029_8_gram47_run box27029_8_gram47_left_eq box27029_8_gram47_right_eq box27029_8_gram48_checked box27029_8_gram49_checked

def box27029_8_gram43 : Tree 12 := .split 1 0xa1b5 3 11 (-63598047790913) box27029_8_gram44 box27029_8_gram47
private theorem box27029_8_gram43_checked : box27029_8_gram43.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram42_left = true :=
  Tree.checkToFrom_split_eq box27029_8_gram43_run box27029_8_gram43_left_eq box27029_8_gram43_right_eq box27029_8_gram44_checked box27029_8_gram47_checked

private def box27029_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram42_right.bind (run row27029Orientation.signs 27 0xba43b4a0a3b8b3a8ba75b783a072703173a5a3b4a4b3a253a3503250a0b4b451a051a4b0541073b871b5b04350b1b781b051b431b031))).map Grid.toRows)
private def box27029_8_gram50_run0 : Option (Grid 12) := box27029_8_gram50_run0Rows.map Grid.ofRows
private theorem box27029_8_gram50_run0_eq : (box27029_8_gram42_right.bind (run row27029Orientation.signs 27 0xba43b4a0a3b8b3a8ba75b783a072703173a5a3b4a4b3a253a3503250a0b4b451a051a4b0541073b871b5b04350b1b781b051b431b031)) = box27029_8_gram50_run0 := by decide +kernel

private theorem box27029_8_gram50_run : box27029_8_gram42_right.bind (run row27029Orientation.signs 27 0xba43b4a0a3b8b3a8ba75b783a072703173a5a3b4a4b3a253a3503250a0b4b451a051a4b0541073b871b5b04350b1b781b051b431b031) = box27029_8_gram50_run0 :=
  box27029_8_gram50_run0_eq

def box27029_8_gram50 : Tree 12 := .close 27 0xba43b4a0a3b8b3a8ba75b783a072703173a5a3b4a4b3a253a3503250a0b4b451a051a4b0541073b871b5b04350b1b781b051b431b031
private theorem box27029_8_gram50_checked : box27029_8_gram50.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box27029_8_gram50_run (by decide +kernel)

def box27029_8_gram42 : Tree 12 := .split 4 0xa053a3b873b8a3b5 1 11 (141768781654436) box27029_8_gram43 box27029_8_gram50
private theorem box27029_8_gram42_checked : box27029_8_gram42.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram41_left = true :=
  Tree.checkToFrom_split_eq box27029_8_gram42_run box27029_8_gram42_left_eq box27029_8_gram42_right_eq box27029_8_gram43_checked box27029_8_gram50_checked

private theorem box27029_8_gram51_run : box27029_8_gram41_right.bind (run row27029Orientation.signs 0 0x0) = box27029_8_gram41_right :=
  run_from_zero row27029Orientation.signs 0 box27029_8_gram41_right

private def box27029_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram41_right 0 0 1 11 (141768781654436) false).map Grid.toRows)
private def box27029_8_gram51_left : Option (Grid 12) := box27029_8_gram51_leftRows.map Grid.ofRows
private theorem box27029_8_gram51_left_eq : splitChild? row27029Orientation.signs box27029_8_gram41_right 0 0 1 11 (141768781654436) false = box27029_8_gram51_left := by decide +kernel

private def box27029_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram41_right 0 0 1 11 (141768781654436) true).map Grid.toRows)
private def box27029_8_gram51_right : Option (Grid 12) := box27029_8_gram51_rightRows.map Grid.ofRows
private theorem box27029_8_gram51_right_eq : splitChild? row27029Orientation.signs box27029_8_gram41_right 0 0 1 11 (141768781654436) true = box27029_8_gram51_right := by decide +kernel

private def box27029_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram51_left.bind (run row27029Orientation.signs 5 0xb4515410a1b550b1b031))).map Grid.toRows)
private def box27029_8_gram52_run0 : Option (Grid 12) := box27029_8_gram52_run0Rows.map Grid.ofRows
private theorem box27029_8_gram52_run0_eq : (box27029_8_gram51_left.bind (run row27029Orientation.signs 5 0xb4515410a1b550b1b031)) = box27029_8_gram52_run0 := by decide +kernel

private theorem box27029_8_gram52_run : box27029_8_gram51_left.bind (run row27029Orientation.signs 5 0xb4515410a1b550b1b031) = box27029_8_gram52_run0 :=
  box27029_8_gram52_run0_eq

private def box27029_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram52_run0 0 0 3 11 (-36020038862366) false).map Grid.toRows)
private def box27029_8_gram52_left : Option (Grid 12) := box27029_8_gram52_leftRows.map Grid.ofRows
private theorem box27029_8_gram52_left_eq : splitChild? row27029Orientation.signs box27029_8_gram52_run0 0 0 3 11 (-36020038862366) false = box27029_8_gram52_left := by decide +kernel

private def box27029_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram52_run0 0 0 3 11 (-36020038862366) true).map Grid.toRows)
private def box27029_8_gram52_right : Option (Grid 12) := box27029_8_gram52_rightRows.map Grid.ofRows
private theorem box27029_8_gram52_right_eq : splitChild? row27029Orientation.signs box27029_8_gram52_run0 0 0 3 11 (-36020038862366) true = box27029_8_gram52_right := by decide +kernel

private def box27029_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram52_left.bind (run row27029Orientation.signs 6 0xa051b410a3b8b05350b1b031))).map Grid.toRows)
private def box27029_8_gram53_run0 : Option (Grid 12) := box27029_8_gram53_run0Rows.map Grid.ofRows
private theorem box27029_8_gram53_run0_eq : (box27029_8_gram52_left.bind (run row27029Orientation.signs 6 0xa051b410a3b8b05350b1b031)) = box27029_8_gram53_run0 := by decide +kernel

private theorem box27029_8_gram53_run : box27029_8_gram52_left.bind (run row27029Orientation.signs 6 0xa051b410a3b8b05350b1b031) = box27029_8_gram53_run0 :=
  box27029_8_gram53_run0_eq

private def box27029_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram53_run0 0 0 1 11 (130878110880024) false).map Grid.toRows)
private def box27029_8_gram53_left : Option (Grid 12) := box27029_8_gram53_leftRows.map Grid.ofRows
private theorem box27029_8_gram53_left_eq : splitChild? row27029Orientation.signs box27029_8_gram53_run0 0 0 1 11 (130878110880024) false = box27029_8_gram53_left := by decide +kernel

private def box27029_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram53_run0 0 0 1 11 (130878110880024) true).map Grid.toRows)
private def box27029_8_gram53_right : Option (Grid 12) := box27029_8_gram53_rightRows.map Grid.ofRows
private theorem box27029_8_gram53_right_eq : splitChild? row27029Orientation.signs box27029_8_gram53_run0 0 0 1 11 (130878110880024) true = box27029_8_gram53_right := by decide +kernel

private def box27029_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram53_left.bind (run row27029Orientation.signs 32 0xb064605465b364b354b3b4636352605264a9a6b365b363503210a3b463b460b465b3605363722180321064a9a4b873b8a3b5ba7565b376b163b1b781827161b0218063b482b381b3b2538143804365b064b0325064a9a4b884b353b160b150b1b431b031))).map Grid.toRows)
private def box27029_8_gram54_run0 : Option (Grid 12) := box27029_8_gram54_run0Rows.map Grid.ofRows
private theorem box27029_8_gram54_run0_eq : (box27029_8_gram53_left.bind (run row27029Orientation.signs 32 0xb064605465b364b354b3b4636352605264a9a6b365b363503210a3b463b460b465b3605363722180321064a9a4b873b8a3b5ba7565b376b163b1b781827161b0218063b482b381b3b2538143804365b064b0325064a9a4b884b353b160b150b1b431b031)) = box27029_8_gram54_run0 := by decide +kernel

private def box27029_8_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram54_run0.bind (run row27029Orientation.signs 18 0xb064605465b364b354b3b4636352605264a9a6b365b363503210a3b463b460b465b36053))).map Grid.toRows)
private def box27029_8_gram54_run32 : Option (Grid 12) := box27029_8_gram54_run32Rows.map Grid.ofRows
private theorem box27029_8_gram54_run32_eq : (box27029_8_gram54_run0.bind (run row27029Orientation.signs 18 0xb064605465b364b354b3b4636352605264a9a6b365b363503210a3b463b460b465b36053)) = box27029_8_gram54_run32 := by decide +kernel

private theorem box27029_8_gram54_run : box27029_8_gram53_left.bind (run row27029Orientation.signs 50 0xb064605465b364b354b3b4636352605264a9a6b365b363503210a3b463b460b465b3605363722180321064a9a4b873b8a3b5ba7565b376b163b1b781827161b0218063b482b381b3b2538143804365b064b0325064a9a4b884b353b160b150b1b431b031) = box27029_8_gram54_run32 :=
  run_from_eq row27029Orientation.signs 32 18 0xb064605465b364b354b3b4636352605264a9a6b365b363503210a3b463b460b465b3605363722180321064a9a4b873b8a3b5ba7565b376b163b1b781827161b0218063b482b381b3b2538143804365b064b0325064a9a4b884b353b160b150b1b431b031 box27029_8_gram54_run0_eq (box27029_8_gram54_run32_eq)

def box27029_8_gram54 : Tree 12 := .close 50 0xb064605465b364b354b3b4636352605264a9a6b365b363503210a3b463b460b465b3605363722180321064a9a4b873b8a3b5ba7565b376b163b1b781827161b0218063b482b381b3b2538143804365b064b0325064a9a4b884b353b160b150b1b431b031
private theorem box27029_8_gram54_checked : box27029_8_gram54.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram53_left = true :=
  Tree.checkToFrom_close_eq box27029_8_gram54_run (by decide +kernel)

private def box27029_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram53_right.bind (run row27029Orientation.signs 32 0xb46064a9a49660b4a694a6b364b363526052a3b164a9a3b463b4a6b365b364b3a1726352a480218064a9ba75a3b4a0b4a6b365b3a0826352a3b18271b721a4802180ba7565b3a082a17263528271b7212180635063b865b3a283a072a281708186718271218063b8a3b482b3b25381438043637276b165b160b1867161b03250a4b873b571b561b5a0b484b353b1a0b170b150b1b781b431b031))).map Grid.toRows)
private def box27029_8_gram55_run0 : Option (Grid 12) := box27029_8_gram55_run0Rows.map Grid.ofRows
private theorem box27029_8_gram55_run0_eq : (box27029_8_gram53_right.bind (run row27029Orientation.signs 32 0xb46064a9a49660b4a694a6b364b363526052a3b164a9a3b463b4a6b365b364b3a1726352a480218064a9ba75a3b4a0b4a6b365b3a0826352a3b18271b721a4802180ba7565b3a082a17263528271b7212180635063b865b3a283a072a281708186718271218063b8a3b482b3b25381438043637276b165b160b1867161b03250a4b873b571b561b5a0b484b353b1a0b170b150b1b781b431b031)) = box27029_8_gram55_run0 := by decide +kernel

private def box27029_8_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram55_run0.bind (run row27029Orientation.signs 32 0xb46064a9a49660b4a694a6b364b363526052a3b164a9a3b463b4a6b365b364b3a1726352a480218064a9ba75a3b4a0b4a6b365b3a0826352a3b18271b721a4802180ba7565b3a082a17263528271b7212180635063b865b3a283))).map Grid.toRows)
private def box27029_8_gram55_run32 : Option (Grid 12) := box27029_8_gram55_run32Rows.map Grid.ofRows
private theorem box27029_8_gram55_run32_eq : (box27029_8_gram55_run0.bind (run row27029Orientation.signs 32 0xb46064a9a49660b4a694a6b364b363526052a3b164a9a3b463b4a6b365b364b3a1726352a480218064a9ba75a3b4a0b4a6b365b3a0826352a3b18271b721a4802180ba7565b3a082a17263528271b7212180635063b865b3a283)) = box27029_8_gram55_run32 := by decide +kernel

private def box27029_8_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram55_run32.bind (run row27029Orientation.signs 13 0xb46064a9a49660b4a694a6b364b363526052a3b164a9a3b463b4))).map Grid.toRows)
private def box27029_8_gram55_run64 : Option (Grid 12) := box27029_8_gram55_run64Rows.map Grid.ofRows
private theorem box27029_8_gram55_run64_eq : (box27029_8_gram55_run32.bind (run row27029Orientation.signs 13 0xb46064a9a49660b4a694a6b364b363526052a3b164a9a3b463b4)) = box27029_8_gram55_run64 := by decide +kernel

private theorem box27029_8_gram55_run : box27029_8_gram53_right.bind (run row27029Orientation.signs 77 0xb46064a9a49660b4a694a6b364b363526052a3b164a9a3b463b4a6b365b364b3a1726352a480218064a9ba75a3b4a0b4a6b365b3a0826352a3b18271b721a4802180ba7565b3a082a17263528271b7212180635063b865b3a283a072a281708186718271218063b8a3b482b3b25381438043637276b165b160b1867161b03250a4b873b571b561b5a0b484b353b1a0b170b150b1b781b431b031) = box27029_8_gram55_run64 :=
  run_from_eq row27029Orientation.signs 32 45 0xb46064a9a49660b4a694a6b364b363526052a3b164a9a3b463b4a6b365b364b3a1726352a480218064a9ba75a3b4a0b4a6b365b3a0826352a3b18271b721a4802180ba7565b3a082a17263528271b7212180635063b865b3a283a072a281708186718271218063b8a3b482b3b25381438043637276b165b160b1867161b03250a4b873b571b561b5a0b484b353b1a0b170b150b1b781b431b031 box27029_8_gram55_run0_eq (run_from_eq row27029Orientation.signs 32 13 0xb46064a9a49660b4a694a6b364b363526052a3b164a9a3b463b4a6b365b364b3a1726352a480218064a9ba75a3b4a0b4a6b365b3a0826352a3b18271b721a4802180ba7565b3a082a17263528271b7212180635063b865b3a283 box27029_8_gram55_run32_eq (box27029_8_gram55_run64_eq))

def box27029_8_gram55 : Tree 12 := .close 77 0xb46064a9a49660b4a694a6b364b363526052a3b164a9a3b463b4a6b365b364b3a1726352a480218064a9ba75a3b4a0b4a6b365b3a0826352a3b18271b721a4802180ba7565b3a082a17263528271b7212180635063b865b3a283a072a281708186718271218063b8a3b482b3b25381438043637276b165b160b1867161b03250a4b873b571b561b5a0b484b353b1a0b170b150b1b781b431b031
private theorem box27029_8_gram55_checked : box27029_8_gram55.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram53_right = true :=
  Tree.checkToFrom_close_eq box27029_8_gram55_run (by decide +kernel)

def box27029_8_gram53 : Tree 12 := .split 6 0xa051b410a3b8b05350b1b031 1 11 (130878110880024) box27029_8_gram54 box27029_8_gram55
private theorem box27029_8_gram53_checked : box27029_8_gram53.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram52_left = true :=
  Tree.checkToFrom_split_eq box27029_8_gram53_run box27029_8_gram53_left_eq box27029_8_gram53_right_eq box27029_8_gram54_checked box27029_8_gram55_checked

private def box27029_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram52_right.bind (run row27029Orientation.signs 26 0x218082b3b2533210218082b3b2533210218063b882b3b25386713280321081438043a051218084b382b380b353b150b1b431b031))).map Grid.toRows)
private def box27029_8_gram56_run0 : Option (Grid 12) := box27029_8_gram56_run0Rows.map Grid.ofRows
private theorem box27029_8_gram56_run0_eq : (box27029_8_gram52_right.bind (run row27029Orientation.signs 26 0x218082b3b2533210218082b3b2533210218063b882b3b25386713280321081438043a051218084b382b380b353b150b1b431b031)) = box27029_8_gram56_run0 := by decide +kernel

private theorem box27029_8_gram56_run : box27029_8_gram52_right.bind (run row27029Orientation.signs 26 0x218082b3b2533210218082b3b2533210218063b882b3b25386713280321081438043a051218084b382b380b353b150b1b431b031) = box27029_8_gram56_run0 :=
  box27029_8_gram56_run0_eq

private def box27029_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram56_run0 0 0 1 11 (130878110880024) false).map Grid.toRows)
private def box27029_8_gram56_left : Option (Grid 12) := box27029_8_gram56_leftRows.map Grid.ofRows
private theorem box27029_8_gram56_left_eq : splitChild? row27029Orientation.signs box27029_8_gram56_run0 0 0 1 11 (130878110880024) false = box27029_8_gram56_left := by decide +kernel

private def box27029_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram56_run0 0 0 1 11 (130878110880024) true).map Grid.toRows)
private def box27029_8_gram56_right : Option (Grid 12) := box27029_8_gram56_rightRows.map Grid.ofRows
private theorem box27029_8_gram56_right_eq : splitChild? row27029Orientation.signs box27029_8_gram56_run0 0 0 1 11 (130878110880024) true = box27029_8_gram56_right := by decide +kernel

private def box27029_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram56_left.bind (run row27029Orientation.signs 32 0x63977396937697a5736593b463b495b365b364b3b963635276212180321064a9a67593b463b465b364b382b3b963b2536352a451762161b032802180321093b463b465b382b3b953814380436372a17260b1762164b061b032802180a28773b593b484b354b382b380b3b25376b165b153b160b1b431b03161b03210))).map Grid.toRows)
private def box27029_8_gram57_run0 : Option (Grid 12) := box27029_8_gram57_run0Rows.map Grid.ofRows
private theorem box27029_8_gram57_run0_eq : (box27029_8_gram56_left.bind (run row27029Orientation.signs 32 0x63977396937697a5736593b463b495b365b364b3b963635276212180321064a9a67593b463b465b364b382b3b963b2536352a451762161b032802180321093b463b465b382b3b953814380436372a17260b1762164b061b032802180a28773b593b484b354b382b380b3b25376b165b153b160b1b431b03161b03210)) = box27029_8_gram57_run0 := by decide +kernel

private def box27029_8_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram57_run0.bind (run row27029Orientation.signs 30 0x63977396937697a5736593b463b495b365b364b3b963635276212180321064a9a67593b463b465b364b382b3b963b2536352a451762161b032802180))).map Grid.toRows)
private def box27029_8_gram57_run32 : Option (Grid 12) := box27029_8_gram57_run32Rows.map Grid.ofRows
private theorem box27029_8_gram57_run32_eq : (box27029_8_gram57_run0.bind (run row27029Orientation.signs 30 0x63977396937697a5736593b463b495b365b364b3b963635276212180321064a9a67593b463b465b364b382b3b963b2536352a451762161b032802180)) = box27029_8_gram57_run32 := by decide +kernel

private theorem box27029_8_gram57_run : box27029_8_gram56_left.bind (run row27029Orientation.signs 62 0x63977396937697a5736593b463b495b365b364b3b963635276212180321064a9a67593b463b465b364b382b3b963b2536352a451762161b032802180321093b463b465b382b3b953814380436372a17260b1762164b061b032802180a28773b593b484b354b382b380b3b25376b165b153b160b1b431b03161b03210) = box27029_8_gram57_run32 :=
  run_from_eq row27029Orientation.signs 32 30 0x63977396937697a5736593b463b495b365b364b3b963635276212180321064a9a67593b463b465b364b382b3b963b2536352a451762161b032802180321093b463b465b382b3b953814380436372a17260b1762164b061b032802180a28773b593b484b354b382b380b3b25376b165b153b160b1b431b03161b03210 box27029_8_gram57_run0_eq (box27029_8_gram57_run32_eq)

def box27029_8_gram57 : Tree 12 := .close 62 0x63977396937697a5736593b463b495b365b364b3b963635276212180321064a9a67593b463b465b364b382b3b963b2536352a451762161b032802180321093b463b465b382b3b953814380436372a17260b1762164b061b032802180a28773b593b484b354b382b380b3b25376b165b153b160b1b431b03161b03210
private theorem box27029_8_gram57_checked : box27029_8_gram57.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram56_left = true :=
  Tree.checkToFrom_close_eq box27029_8_gram57_run (by decide +kernel)

private def box27029_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram56_right.bind (run row27029Orientation.signs 32 0x60b4b064605464b354b3b46363526052321064a9a67565b36352762161b0a480218063b865b382b381438043a0826372a07265b170b160b170818671762161b021803250a28773b571b561b5a0b484b382b3b25376b153b150b1b781b431b031))).map Grid.toRows)
private def box27029_8_gram58_run0 : Option (Grid 12) := box27029_8_gram58_run0Rows.map Grid.ofRows
private theorem box27029_8_gram58_run0_eq : (box27029_8_gram56_right.bind (run row27029Orientation.signs 32 0x60b4b064605464b354b3b46363526052321064a9a67565b36352762161b0a480218063b865b382b381438043a0826372a07265b170b160b170818671762161b021803250a28773b571b561b5a0b484b382b3b25376b153b150b1b781b431b031)) = box27029_8_gram58_run0 := by decide +kernel

private def box27029_8_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram58_run0.bind (run row27029Orientation.signs 16 0x60b4b064605464b354b3b46363526052321064a9a67565b36352762161b0a480))).map Grid.toRows)
private def box27029_8_gram58_run32 : Option (Grid 12) := box27029_8_gram58_run32Rows.map Grid.ofRows
private theorem box27029_8_gram58_run32_eq : (box27029_8_gram58_run0.bind (run row27029Orientation.signs 16 0x60b4b064605464b354b3b46363526052321064a9a67565b36352762161b0a480)) = box27029_8_gram58_run32 := by decide +kernel

private theorem box27029_8_gram58_run : box27029_8_gram56_right.bind (run row27029Orientation.signs 48 0x60b4b064605464b354b3b46363526052321064a9a67565b36352762161b0a480218063b865b382b381438043a0826372a07265b170b160b170818671762161b021803250a28773b571b561b5a0b484b382b3b25376b153b150b1b781b431b031) = box27029_8_gram58_run32 :=
  run_from_eq row27029Orientation.signs 32 16 0x60b4b064605464b354b3b46363526052321064a9a67565b36352762161b0a480218063b865b382b381438043a0826372a07265b170b160b170818671762161b021803250a28773b571b561b5a0b484b382b3b25376b153b150b1b781b431b031 box27029_8_gram58_run0_eq (box27029_8_gram58_run32_eq)

def box27029_8_gram58 : Tree 12 := .close 48 0x60b4b064605464b354b3b46363526052321064a9a67565b36352762161b0a480218063b865b382b381438043a0826372a07265b170b160b170818671762161b021803250a28773b571b561b5a0b484b382b3b25376b153b150b1b781b431b031
private theorem box27029_8_gram58_checked : box27029_8_gram58.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram56_right = true :=
  Tree.checkToFrom_close_eq box27029_8_gram58_run (by decide +kernel)

def box27029_8_gram56 : Tree 12 := .split 26 0x218082b3b2533210218082b3b2533210218063b882b3b25386713280321081438043a051218084b382b380b353b150b1b431b031 1 11 (130878110880024) box27029_8_gram57 box27029_8_gram58
private theorem box27029_8_gram56_checked : box27029_8_gram56.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram52_right = true :=
  Tree.checkToFrom_split_eq box27029_8_gram56_run box27029_8_gram56_left_eq box27029_8_gram56_right_eq box27029_8_gram57_checked box27029_8_gram58_checked

def box27029_8_gram52 : Tree 12 := .split 5 0xb4515410a1b550b1b031 3 11 (-36020038862366) box27029_8_gram53 box27029_8_gram56
private theorem box27029_8_gram52_checked : box27029_8_gram52.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram51_left = true :=
  Tree.checkToFrom_split_eq box27029_8_gram52_run box27029_8_gram52_left_eq box27029_8_gram52_right_eq box27029_8_gram53_checked box27029_8_gram56_checked

private def box27029_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram51_right.bind (run row27029Orientation.signs 17 0x4210321065a7a175217576b18671a0512150541073b571b561b550b1b781b051b031))).map Grid.toRows)
private def box27029_8_gram59_run0 : Option (Grid 12) := box27029_8_gram59_run0Rows.map Grid.ofRows
private theorem box27029_8_gram59_run0_eq : (box27029_8_gram51_right.bind (run row27029Orientation.signs 17 0x4210321065a7a175217576b18671a0512150541073b571b561b550b1b781b051b031)) = box27029_8_gram59_run0 := by decide +kernel

private theorem box27029_8_gram59_run : box27029_8_gram51_right.bind (run row27029Orientation.signs 17 0x4210321065a7a175217576b18671a0512150541073b571b561b550b1b781b051b031) = box27029_8_gram59_run0 :=
  box27029_8_gram59_run0_eq

private def box27029_8_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram59_run0 0 0 3 11 (-36020038862366) false).map Grid.toRows)
private def box27029_8_gram59_left : Option (Grid 12) := box27029_8_gram59_leftRows.map Grid.ofRows
private theorem box27029_8_gram59_left_eq : splitChild? row27029Orientation.signs box27029_8_gram59_run0 0 0 3 11 (-36020038862366) false = box27029_8_gram59_left := by decide +kernel

private def box27029_8_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram59_run0 0 0 3 11 (-36020038862366) true).map Grid.toRows)
private def box27029_8_gram59_right : Option (Grid 12) := box27029_8_gram59_rightRows.map Grid.ofRows
private theorem box27029_8_gram59_right_eq : splitChild? row27029Orientation.signs box27029_8_gram59_run0 0 0 3 11 (-36020038862366) true = box27029_8_gram59_right := by decide +kernel

private def box27029_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram59_left.bind (run row27029Orientation.signs 21 0x8043a072a28782b3b2533250a4b384b350b1b4517031a3b873b8a3b554b3b053b04350b1b451b431b031))).map Grid.toRows)
private def box27029_8_gram60_run0 : Option (Grid 12) := box27029_8_gram60_run0Rows.map Grid.ofRows
private theorem box27029_8_gram60_run0_eq : (box27029_8_gram59_left.bind (run row27029Orientation.signs 21 0x8043a072a28782b3b2533250a4b384b350b1b4517031a3b873b8a3b554b3b053b04350b1b451b431b031)) = box27029_8_gram60_run0 := by decide +kernel

private theorem box27029_8_gram60_run : box27029_8_gram59_left.bind (run row27029Orientation.signs 21 0x8043a072a28782b3b2533250a4b384b350b1b4517031a3b873b8a3b554b3b053b04350b1b451b431b031) = box27029_8_gram60_run0 :=
  box27029_8_gram60_run0_eq

private def box27029_8_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram60_run0 0 0 1 11 (152659452428848) false).map Grid.toRows)
private def box27029_8_gram60_left : Option (Grid 12) := box27029_8_gram60_leftRows.map Grid.ofRows
private theorem box27029_8_gram60_left_eq : splitChild? row27029Orientation.signs box27029_8_gram60_run0 0 0 1 11 (152659452428848) false = box27029_8_gram60_left := by decide +kernel

private def box27029_8_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram60_run0 0 0 1 11 (152659452428848) true).map Grid.toRows)
private def box27029_8_gram60_right : Option (Grid 12) := box27029_8_gram60_rightRows.map Grid.ofRows
private theorem box27029_8_gram60_right_eq : splitChild? row27029Orientation.signs box27029_8_gram60_run0 0 0 1 11 (152659452428848) true = box27029_8_gram60_right := by decide +kernel

private def box27029_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram60_left.bind (run row27029Orientation.signs 32 0x642042b660b4425064a9a6b3a4b3a382a372637273a582b3a283b253a372423121803250a28350b1a3b482b380b3b253b0438271b451a341325063b854b376b150b1a481a1b584b3b451b431b031))).map Grid.toRows)
private def box27029_8_gram61_run0 : Option (Grid 12) := box27029_8_gram61_run0Rows.map Grid.ofRows
private theorem box27029_8_gram61_run0_eq : (box27029_8_gram60_left.bind (run row27029Orientation.signs 32 0x642042b660b4425064a9a6b3a4b3a382a372637273a582b3a283b253a372423121803250a28350b1a3b482b380b3b253b0438271b451a341325063b854b376b150b1a481a1b584b3b451b431b031)) = box27029_8_gram61_run0 := by decide +kernel

private def box27029_8_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram61_run0.bind (run row27029Orientation.signs 7 0x642042b660b4425064a9a6b3a4b3))).map Grid.toRows)
private def box27029_8_gram61_run32 : Option (Grid 12) := box27029_8_gram61_run32Rows.map Grid.ofRows
private theorem box27029_8_gram61_run32_eq : (box27029_8_gram61_run0.bind (run row27029Orientation.signs 7 0x642042b660b4425064a9a6b3a4b3)) = box27029_8_gram61_run32 := by decide +kernel

private theorem box27029_8_gram61_run : box27029_8_gram60_left.bind (run row27029Orientation.signs 39 0x642042b660b4425064a9a6b3a4b3a382a372637273a582b3a283b253a372423121803250a28350b1a3b482b380b3b253b0438271b451a341325063b854b376b150b1a481a1b584b3b451b431b031) = box27029_8_gram61_run32 :=
  run_from_eq row27029Orientation.signs 32 7 0x642042b660b4425064a9a6b3a4b3a382a372637273a582b3a283b253a372423121803250a28350b1a3b482b380b3b253b0438271b451a341325063b854b376b150b1a481a1b584b3b451b431b031 box27029_8_gram61_run0_eq (box27029_8_gram61_run32_eq)

def box27029_8_gram61 : Tree 12 := .close 39 0x642042b660b4425064a9a6b3a4b3a382a372637273a582b3a283b253a372423121803250a28350b1a3b482b380b3b253b0438271b451a341325063b854b376b150b1a481a1b584b3b451b431b031
private theorem box27029_8_gram61_checked : box27029_8_gram61.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram60_left = true :=
  Tree.checkToFrom_close_eq box27029_8_gram61_run (by decide +kernel)

private def box27029_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram60_right.bind (run row27029Orientation.signs 29 0x32a773a5a3b4a283ba53a382b4a032a8a3b4a4b382b3b253a372a0727031a280a350325073b873b570b5a0b480b350b1b781b451b051b431b031))).map Grid.toRows)
private def box27029_8_gram62_run0 : Option (Grid 12) := box27029_8_gram62_run0Rows.map Grid.ofRows
private theorem box27029_8_gram62_run0_eq : (box27029_8_gram60_right.bind (run row27029Orientation.signs 29 0x32a773a5a3b4a283ba53a382b4a032a8a3b4a4b382b3b253a372a0727031a280a350325073b873b570b5a0b480b350b1b781b451b051b431b031)) = box27029_8_gram62_run0 := by decide +kernel

private theorem box27029_8_gram62_run : box27029_8_gram60_right.bind (run row27029Orientation.signs 29 0x32a773a5a3b4a283ba53a382b4a032a8a3b4a4b382b3b253a372a0727031a280a350325073b873b570b5a0b480b350b1b781b451b051b431b031) = box27029_8_gram62_run0 :=
  box27029_8_gram62_run0_eq

def box27029_8_gram62 : Tree 12 := .close 29 0x32a773a5a3b4a283ba53a382b4a032a8a3b4a4b382b3b253a372a0727031a280a350325073b873b570b5a0b480b350b1b781b451b051b431b031
private theorem box27029_8_gram62_checked : box27029_8_gram62.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram60_right = true :=
  Tree.checkToFrom_close_eq box27029_8_gram62_run (by decide +kernel)

def box27029_8_gram60 : Tree 12 := .split 21 0x8043a072a28782b3b2533250a4b384b350b1b4517031a3b873b8a3b554b3b053b04350b1b451b431b031 1 11 (152659452428848) box27029_8_gram61 box27029_8_gram62
private theorem box27029_8_gram60_checked : box27029_8_gram60.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram59_left = true :=
  Tree.checkToFrom_split_eq box27029_8_gram60_run box27029_8_gram60_left_eq box27029_8_gram60_right_eq box27029_8_gram61_checked box27029_8_gram62_checked

private def box27029_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram59_right.bind (run row27029Orientation.signs 32 0x506465b364a963b8a694a6b3a4b364b3a382a3727352635260528671a27182712180321064a9a6b8a3b863b832b871b5ba75a1752175b76586b365b3a4b3a2b382b3b283b253635286718271b4512180321071b5ba752175b76565b382b3b253635282713210a3b863b8a3b571b5ba752175b76565b36352867171b5b76565b36352321065b3635265b363522180321065b354b382b380b3b253b0536372735250b1b4512180321054b380b3b053804350b1b451218063b873b584b354b382b380b3b253b053b043b451b431))).map Grid.toRows)
private def box27029_8_gram63_run0 : Option (Grid 12) := box27029_8_gram63_run0Rows.map Grid.ofRows
private theorem box27029_8_gram63_run0_eq : (box27029_8_gram59_right.bind (run row27029Orientation.signs 32 0x506465b364a963b8a694a6b3a4b364b3a382a3727352635260528671a27182712180321064a9a6b8a3b863b832b871b5ba75a1752175b76586b365b3a4b3a2b382b3b283b253635286718271b4512180321071b5ba752175b76565b382b3b253635282713210a3b863b8a3b571b5ba752175b76565b36352867171b5b76565b36352321065b3635265b363522180321065b354b382b380b3b253b0536372735250b1b4512180321054b380b3b053804350b1b451218063b873b584b354b382b380b3b253b053b043b451b431)) = box27029_8_gram63_run0 := by decide +kernel

private def box27029_8_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram63_run0.bind (run row27029Orientation.signs 32 0x506465b364a963b8a694a6b3a4b364b3a382a3727352635260528671a27182712180321064a9a6b8a3b863b832b871b5ba75a1752175b76586b365b3a4b3a2b382b3b283b253635286718271b4512180321071b5ba752175b76565b382b3b253635282713210a3b863b8a3b571b5ba752175b76565b36352867171b5b76565b36352321065b3635265b36352))).map Grid.toRows)
private def box27029_8_gram63_run32 : Option (Grid 12) := box27029_8_gram63_run32Rows.map Grid.ofRows
private theorem box27029_8_gram63_run32_eq : (box27029_8_gram63_run0.bind (run row27029Orientation.signs 32 0x506465b364a963b8a694a6b3a4b364b3a382a3727352635260528671a27182712180321064a9a6b8a3b863b832b871b5ba75a1752175b76586b365b3a4b3a2b382b3b283b253635286718271b4512180321071b5ba752175b76565b382b3b253635282713210a3b863b8a3b571b5ba752175b76565b36352867171b5b76565b36352321065b3635265b36352)) = box27029_8_gram63_run32 := by decide +kernel

private def box27029_8_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram63_run32.bind (run row27029Orientation.signs 32 0x506465b364a963b8a694a6b3a4b364b3a382a3727352635260528671a27182712180321064a9a6b8a3b863b832b871b5ba75a1752175b76586b365b3a4b3a2b382b3b283b253635286718271))).map Grid.toRows)
private def box27029_8_gram63_run64 : Option (Grid 12) := box27029_8_gram63_run64Rows.map Grid.ofRows
private theorem box27029_8_gram63_run64_eq : (box27029_8_gram63_run32.bind (run row27029Orientation.signs 32 0x506465b364a963b8a694a6b3a4b364b3a382a3727352635260528671a27182712180321064a9a6b8a3b863b832b871b5ba75a1752175b76586b365b3a4b3a2b382b3b283b253635286718271)) = box27029_8_gram63_run64 := by decide +kernel

private def box27029_8_gram63_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram63_run64.bind (run row27029Orientation.signs 6 0x506465b364a963b8a694a6b3))).map Grid.toRows)
private def box27029_8_gram63_run96 : Option (Grid 12) := box27029_8_gram63_run96Rows.map Grid.ofRows
private theorem box27029_8_gram63_run96_eq : (box27029_8_gram63_run64.bind (run row27029Orientation.signs 6 0x506465b364a963b8a694a6b3)) = box27029_8_gram63_run96 := by decide +kernel

private theorem box27029_8_gram63_run : box27029_8_gram59_right.bind (run row27029Orientation.signs 102 0x506465b364a963b8a694a6b3a4b364b3a382a3727352635260528671a27182712180321064a9a6b8a3b863b832b871b5ba75a1752175b76586b365b3a4b3a2b382b3b283b253635286718271b4512180321071b5ba752175b76565b382b3b253635282713210a3b863b8a3b571b5ba752175b76565b36352867171b5b76565b36352321065b3635265b363522180321065b354b382b380b3b253b0536372735250b1b4512180321054b380b3b053804350b1b451218063b873b584b354b382b380b3b253b053b043b451b431) = box27029_8_gram63_run96 :=
  run_from_eq row27029Orientation.signs 32 70 0x506465b364a963b8a694a6b3a4b364b3a382a3727352635260528671a27182712180321064a9a6b8a3b863b832b871b5ba75a1752175b76586b365b3a4b3a2b382b3b283b253635286718271b4512180321071b5ba752175b76565b382b3b253635282713210a3b863b8a3b571b5ba752175b76565b36352867171b5b76565b36352321065b3635265b363522180321065b354b382b380b3b253b0536372735250b1b4512180321054b380b3b053804350b1b451218063b873b584b354b382b380b3b253b053b043b451b431 box27029_8_gram63_run0_eq (run_from_eq row27029Orientation.signs 32 38 0x506465b364a963b8a694a6b3a4b364b3a382a3727352635260528671a27182712180321064a9a6b8a3b863b832b871b5ba75a1752175b76586b365b3a4b3a2b382b3b283b253635286718271b4512180321071b5ba752175b76565b382b3b253635282713210a3b863b8a3b571b5ba752175b76565b36352867171b5b76565b36352321065b3635265b36352 box27029_8_gram63_run32_eq (run_from_eq row27029Orientation.signs 32 6 0x506465b364a963b8a694a6b3a4b364b3a382a3727352635260528671a27182712180321064a9a6b8a3b863b832b871b5ba75a1752175b76586b365b3a4b3a2b382b3b283b253635286718271 box27029_8_gram63_run64_eq (box27029_8_gram63_run96_eq)))

def box27029_8_gram63 : Tree 12 := .close 102 0x506465b364a963b8a694a6b3a4b364b3a382a3727352635260528671a27182712180321064a9a6b8a3b863b832b871b5ba75a1752175b76586b365b3a4b3a2b382b3b283b253635286718271b4512180321071b5ba752175b76565b382b3b253635282713210a3b863b8a3b571b5ba752175b76565b36352867171b5b76565b36352321065b3635265b363522180321065b354b382b380b3b253b0536372735250b1b4512180321054b380b3b053804350b1b451218063b873b584b354b382b380b3b253b053b043b451b431
private theorem box27029_8_gram63_checked : box27029_8_gram63.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram59_right = true :=
  Tree.checkToFrom_close_eq box27029_8_gram63_run (by decide +kernel)

def box27029_8_gram59 : Tree 12 := .split 17 0x4210321065a7a175217576b18671a0512150541073b571b561b550b1b781b051b031 3 11 (-36020038862366) box27029_8_gram60 box27029_8_gram63
private theorem box27029_8_gram59_checked : box27029_8_gram59.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram51_right = true :=
  Tree.checkToFrom_split_eq box27029_8_gram59_run box27029_8_gram59_left_eq box27029_8_gram59_right_eq box27029_8_gram60_checked box27029_8_gram63_checked

def box27029_8_gram51 : Tree 12 := .split 0 0x0 1 11 (141768781654436) box27029_8_gram52 box27029_8_gram59
private theorem box27029_8_gram51_checked : box27029_8_gram51.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram41_right = true :=
  Tree.checkToFrom_split_eq box27029_8_gram51_run box27029_8_gram51_left_eq box27029_8_gram51_right_eq box27029_8_gram52_checked box27029_8_gram59_checked

def box27029_8_gram41 : Tree 12 := .split 2 0x71b5b051 3 11 (-49809043326639) box27029_8_gram42 box27029_8_gram51
private theorem box27029_8_gram41_checked : box27029_8_gram41.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box27029_8_gram41_run box27029_8_gram41_left_eq box27029_8_gram41_right_eq box27029_8_gram42_checked box27029_8_gram51_checked

private def box27029_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram40_right.bind (run row27029Orientation.signs 9 0x2130321021b5ba75b27550b1b781b051b031))).map Grid.toRows)
private def box27029_8_gram64_run0 : Option (Grid 12) := box27029_8_gram64_run0Rows.map Grid.ofRows
private theorem box27029_8_gram64_run0_eq : (box27029_8_gram40_right.bind (run row27029Orientation.signs 9 0x2130321021b5ba75b27550b1b781b051b031)) = box27029_8_gram64_run0 := by decide +kernel

private theorem box27029_8_gram64_run : box27029_8_gram40_right.bind (run row27029Orientation.signs 9 0x2130321021b5ba75b27550b1b781b051b031) = box27029_8_gram64_run0 :=
  box27029_8_gram64_run0_eq

private def box27029_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram64_run0 0 0 3 11 (-45068875254717) false).map Grid.toRows)
private def box27029_8_gram64_left : Option (Grid 12) := box27029_8_gram64_leftRows.map Grid.ofRows
private theorem box27029_8_gram64_left_eq : splitChild? row27029Orientation.signs box27029_8_gram64_run0 0 0 3 11 (-45068875254717) false = box27029_8_gram64_left := by decide +kernel

private def box27029_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram64_run0 0 0 3 11 (-45068875254717) true).map Grid.toRows)
private def box27029_8_gram64_right : Option (Grid 12) := box27029_8_gram64_rightRows.map Grid.ofRows
private theorem box27029_8_gram64_right_eq : splitChild? row27029Orientation.signs box27029_8_gram64_run0 0 0 3 11 (-45068875254717) true = box27029_8_gram64_right := by decide +kernel

private def box27029_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram64_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_8_gram65_run0 : Option (Grid 12) := box27029_8_gram65_run0Rows.map Grid.ofRows
private theorem box27029_8_gram65_run0_eq : (box27029_8_gram64_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_8_gram65_run0 := by decide +kernel

private theorem box27029_8_gram65_run : box27029_8_gram64_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_8_gram65_run0 :=
  box27029_8_gram65_run0_eq

def box27029_8_gram65 : Tree 12 := .close 1 0xb031
private theorem box27029_8_gram65_checked : box27029_8_gram65.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram64_left = true :=
  Tree.checkToFrom_close_eq box27029_8_gram65_run (by decide +kernel)

private def box27029_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram64_right.bind (run row27029Orientation.signs 32 0xb152b28182712130321032a821b5a3b4a2b382b3b253b143a3b28271b431b4a0a340321021b5a3b4b253b143a0727032a4b0b4a0a2802180321021b582b3b253a0727032a2802180321021b5a0b482b3b2538043a07270328271b451a051504154b02180b4303210a3b8a1b8a2b773b521b570b584b382b381b380b3b253b043b431))).map Grid.toRows)
private def box27029_8_gram66_run0 : Option (Grid 12) := box27029_8_gram66_run0Rows.map Grid.ofRows
private theorem box27029_8_gram66_run0_eq : (box27029_8_gram64_right.bind (run row27029Orientation.signs 32 0xb152b28182712130321032a821b5a3b4a2b382b3b253b143a3b28271b431b4a0a340321021b5a3b4b253b143a0727032a4b0b4a0a2802180321021b582b3b253a0727032a2802180321021b5a0b482b3b2538043a07270328271b451a051504154b02180b4303210a3b8a1b8a2b773b521b570b584b382b381b380b3b253b043b431)) = box27029_8_gram66_run0 := by decide +kernel

private def box27029_8_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram66_run0.bind (run row27029Orientation.signs 32 0xb152b28182712130321032a821b5a3b4a2b382b3b253b143a3b28271b431b4a0a340321021b5a3b4b253b143a0727032a4b0b4a0a2802180321021b582b3b253a072))).map Grid.toRows)
private def box27029_8_gram66_run32 : Option (Grid 12) := box27029_8_gram66_run32Rows.map Grid.ofRows
private theorem box27029_8_gram66_run32_eq : (box27029_8_gram66_run0.bind (run row27029Orientation.signs 32 0xb152b28182712130321032a821b5a3b4a2b382b3b253b143a3b28271b431b4a0a340321021b5a3b4b253b143a0727032a4b0b4a0a2802180321021b582b3b253a072)) = box27029_8_gram66_run32 := by decide +kernel

private def box27029_8_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram66_run32.bind (run row27029Orientation.signs 1 0xb152))).map Grid.toRows)
private def box27029_8_gram66_run64 : Option (Grid 12) := box27029_8_gram66_run64Rows.map Grid.ofRows
private theorem box27029_8_gram66_run64_eq : (box27029_8_gram66_run32.bind (run row27029Orientation.signs 1 0xb152)) = box27029_8_gram66_run64 := by decide +kernel

private theorem box27029_8_gram66_run : box27029_8_gram64_right.bind (run row27029Orientation.signs 65 0xb152b28182712130321032a821b5a3b4a2b382b3b253b143a3b28271b431b4a0a340321021b5a3b4b253b143a0727032a4b0b4a0a2802180321021b582b3b253a0727032a2802180321021b5a0b482b3b2538043a07270328271b451a051504154b02180b4303210a3b8a1b8a2b773b521b570b584b382b381b380b3b253b043b431) = box27029_8_gram66_run64 :=
  run_from_eq row27029Orientation.signs 32 33 0xb152b28182712130321032a821b5a3b4a2b382b3b253b143a3b28271b431b4a0a340321021b5a3b4b253b143a0727032a4b0b4a0a2802180321021b582b3b253a0727032a2802180321021b5a0b482b3b2538043a07270328271b451a051504154b02180b4303210a3b8a1b8a2b773b521b570b584b382b381b380b3b253b043b431 box27029_8_gram66_run0_eq (run_from_eq row27029Orientation.signs 32 1 0xb152b28182712130321032a821b5a3b4a2b382b3b253b143a3b28271b431b4a0a340321021b5a3b4b253b143a0727032a4b0b4a0a2802180321021b582b3b253a072 box27029_8_gram66_run32_eq (box27029_8_gram66_run64_eq))

def box27029_8_gram66 : Tree 12 := .close 65 0xb152b28182712130321032a821b5a3b4a2b382b3b253b143a3b28271b431b4a0a340321021b5a3b4b253b143a0727032a4b0b4a0a2802180321021b582b3b253a0727032a2802180321021b5a0b482b3b2538043a07270328271b451a051504154b02180b4303210a3b8a1b8a2b773b521b570b584b382b381b380b3b253b043b431
private theorem box27029_8_gram66_checked : box27029_8_gram66.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram64_right = true :=
  Tree.checkToFrom_close_eq box27029_8_gram66_run (by decide +kernel)

def box27029_8_gram64 : Tree 12 := .split 9 0x2130321021b5ba75b27550b1b781b051b031 3 11 (-45068875254717) box27029_8_gram65 box27029_8_gram66
private theorem box27029_8_gram64_checked : box27029_8_gram64.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram40_right = true :=
  Tree.checkToFrom_split_eq box27029_8_gram64_run box27029_8_gram64_left_eq box27029_8_gram64_right_eq box27029_8_gram65_checked box27029_8_gram66_checked

def box27029_8_gram40 : Tree 12 := .split 0 0x0 1 11 (163550123203260) box27029_8_gram41 box27029_8_gram64
theorem box27029_8_gram40_checked : box27029_8_gram40.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram38_right = true :=
  Tree.checkToFrom_split_eq box27029_8_gram40_run box27029_8_gram40_left_eq box27029_8_gram40_right_eq box27029_8_gram41_checked box27029_8_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
