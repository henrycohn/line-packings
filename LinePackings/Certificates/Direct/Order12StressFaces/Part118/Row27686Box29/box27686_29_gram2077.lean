module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram2077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2076_left.bind (run row27686Orientation.signs 4 0x9741917375a1a471))).map Grid.toRows)
private def box27686_29_gram2077_run0 : Option (Grid 12) := box27686_29_gram2077_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2077_run0_eq : (box27686_29_gram2076_left.bind (run row27686Orientation.signs 4 0x9741917375a1a471)) = box27686_29_gram2077_run0 := by decide +kernel

private theorem box27686_29_gram2077_run : box27686_29_gram2076_left.bind (run row27686Orientation.signs 4 0x9741917375a1a471) = box27686_29_gram2077_run0 :=
  box27686_29_gram2077_run0_eq

private def box27686_29_gram2077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2077_run0 0 0 3 7 (33128308897353) false).map Grid.toRows)
private def box27686_29_gram2077_left : Option (Grid 12) := box27686_29_gram2077_leftRows.map Grid.ofRows
private theorem box27686_29_gram2077_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2077_run0 0 0 3 7 (33128308897353) false = box27686_29_gram2077_left := by decide +kernel

private def box27686_29_gram2077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2077_run0 0 0 3 7 (33128308897353) true).map Grid.toRows)
private def box27686_29_gram2077_right : Option (Grid 12) := box27686_29_gram2077_rightRows.map Grid.ofRows
private theorem box27686_29_gram2077_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2077_run0 0 0 3 7 (33128308897353) true = box27686_29_gram2077_right := by decide +kernel

private def box27686_29_gram2078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2077_left.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_29_gram2078_run0 : Option (Grid 12) := box27686_29_gram2078_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2078_run0_eq : (box27686_29_gram2077_left.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_29_gram2078_run0 := by decide +kernel

private theorem box27686_29_gram2078_run : box27686_29_gram2077_left.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_29_gram2078_run0 :=
  box27686_29_gram2078_run0_eq

private def box27686_29_gram2078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2078_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram2078_left : Option (Grid 12) := box27686_29_gram2078_leftRows.map Grid.ofRows
private theorem box27686_29_gram2078_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2078_run0 0 0 1 10 (130578416770589) false = box27686_29_gram2078_left := by decide +kernel

private def box27686_29_gram2078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2078_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram2078_right : Option (Grid 12) := box27686_29_gram2078_rightRows.map Grid.ofRows
private theorem box27686_29_gram2078_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2078_run0 0 0 1 10 (130578416770589) true = box27686_29_gram2078_right := by decide +kernel

private def box27686_29_gram2079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2078_left.bind (run row27686Orientation.signs 16 0xa341a490a983978398a098408493a9838073a94084a787a3a073a341a471a051))).map Grid.toRows)
private def box27686_29_gram2079_run0 : Option (Grid 12) := box27686_29_gram2079_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2079_run0_eq : (box27686_29_gram2078_left.bind (run row27686Orientation.signs 16 0xa341a490a983978398a098408493a9838073a94084a787a3a073a341a471a051)) = box27686_29_gram2079_run0 := by decide +kernel

private theorem box27686_29_gram2079_run : box27686_29_gram2078_left.bind (run row27686Orientation.signs 16 0xa341a490a983978398a098408493a9838073a94084a787a3a073a341a471a051) = box27686_29_gram2079_run0 :=
  box27686_29_gram2079_run0_eq

private def box27686_29_gram2079_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2079_run0 0 0 1 7 (-106542349293527) false).map Grid.toRows)
private def box27686_29_gram2079_left : Option (Grid 12) := box27686_29_gram2079_leftRows.map Grid.ofRows
private theorem box27686_29_gram2079_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2079_run0 0 0 1 7 (-106542349293527) false = box27686_29_gram2079_left := by decide +kernel

private def box27686_29_gram2079_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2079_run0 0 0 1 7 (-106542349293527) true).map Grid.toRows)
private def box27686_29_gram2079_right : Option (Grid 12) := box27686_29_gram2079_rightRows.map Grid.ofRows
private theorem box27686_29_gram2079_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2079_run0 0 0 1 7 (-106542349293527) true = box27686_29_gram2079_right := by decide +kernel

private def box27686_29_gram2080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2079_left.bind (run row27686Orientation.signs 9 0xa194917497a3a493a9839173a471a3714371))).map Grid.toRows)
private def box27686_29_gram2080_run0 : Option (Grid 12) := box27686_29_gram2080_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2080_run0_eq : (box27686_29_gram2079_left.bind (run row27686Orientation.signs 9 0xa194917497a3a493a9839173a471a3714371)) = box27686_29_gram2080_run0 := by decide +kernel

private theorem box27686_29_gram2080_run : box27686_29_gram2079_left.bind (run row27686Orientation.signs 9 0xa194917497a3a493a9839173a471a3714371) = box27686_29_gram2080_run0 :=
  box27686_29_gram2080_run0_eq

def box27686_29_gram2080 : Tree 12 := .close 9 0xa194917497a3a493a9839173a471a3714371
private theorem box27686_29_gram2080_checked : box27686_29_gram2080.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2079_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2080_run (by decide +kernel)

private def box27686_29_gram2081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2079_right.bind (run row27686Orientation.signs 7 0xa09490a3a983a073a341a4714371))).map Grid.toRows)
private def box27686_29_gram2081_run0 : Option (Grid 12) := box27686_29_gram2081_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2081_run0_eq : (box27686_29_gram2079_right.bind (run row27686Orientation.signs 7 0xa09490a3a983a073a341a4714371)) = box27686_29_gram2081_run0 := by decide +kernel

private theorem box27686_29_gram2081_run : box27686_29_gram2079_right.bind (run row27686Orientation.signs 7 0xa09490a3a983a073a341a4714371) = box27686_29_gram2081_run0 :=
  box27686_29_gram2081_run0_eq

def box27686_29_gram2081 : Tree 12 := .close 7 0xa09490a3a983a073a341a4714371
private theorem box27686_29_gram2081_checked : box27686_29_gram2081.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2079_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2081_run (by decide +kernel)

def box27686_29_gram2079 : Tree 12 := .split 16 0xa341a490a983978398a098408493a9838073a94084a787a3a073a341a471a051 1 7 (-106542349293527) box27686_29_gram2080 box27686_29_gram2081
private theorem box27686_29_gram2079_checked : box27686_29_gram2079.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2078_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2079_run box27686_29_gram2079_left_eq box27686_29_gram2079_right_eq box27686_29_gram2080_checked box27686_29_gram2081_checked

private def box27686_29_gram2082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2078_right.bind (run row27686Orientation.signs 8 0x98a387a3a341a940a073a471a051a341))).map Grid.toRows)
private def box27686_29_gram2082_run0 : Option (Grid 12) := box27686_29_gram2082_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2082_run0_eq : (box27686_29_gram2078_right.bind (run row27686Orientation.signs 8 0x98a387a3a341a940a073a471a051a341)) = box27686_29_gram2082_run0 := by decide +kernel

private theorem box27686_29_gram2082_run : box27686_29_gram2078_right.bind (run row27686Orientation.signs 8 0x98a387a3a341a940a073a471a051a341) = box27686_29_gram2082_run0 :=
  box27686_29_gram2082_run0_eq

private def box27686_29_gram2082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2082_run0 0 0 1 7 (-106542349293527) false).map Grid.toRows)
private def box27686_29_gram2082_left : Option (Grid 12) := box27686_29_gram2082_leftRows.map Grid.ofRows
private theorem box27686_29_gram2082_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2082_run0 0 0 1 7 (-106542349293527) false = box27686_29_gram2082_left := by decide +kernel

private def box27686_29_gram2082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2082_run0 0 0 1 7 (-106542349293527) true).map Grid.toRows)
private def box27686_29_gram2082_right : Option (Grid 12) := box27686_29_gram2082_rightRows.map Grid.ofRows
private theorem box27686_29_gram2082_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2082_run0 0 0 1 7 (-106542349293527) true = box27686_29_gram2082_right := by decide +kernel

private def box27686_29_gram2083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2082_left.bind (run row27686Orientation.signs 16 0xa09490a3a983a34198a0a940984084a78493a983a0738073a471a37143717031))).map Grid.toRows)
private def box27686_29_gram2083_run0 : Option (Grid 12) := box27686_29_gram2083_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2083_run0_eq : (box27686_29_gram2082_left.bind (run row27686Orientation.signs 16 0xa09490a3a983a34198a0a940984084a78493a983a0738073a471a37143717031)) = box27686_29_gram2083_run0 := by decide +kernel

private theorem box27686_29_gram2083_run : box27686_29_gram2082_left.bind (run row27686Orientation.signs 16 0xa09490a3a983a34198a0a940984084a78493a983a0738073a471a37143717031) = box27686_29_gram2083_run0 :=
  box27686_29_gram2083_run0_eq

def box27686_29_gram2083 : Tree 12 := .close 16 0xa09490a3a983a34198a0a940984084a78493a983a0738073a471a37143717031
private theorem box27686_29_gram2083_checked : box27686_29_gram2083.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2082_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2083_run (by decide +kernel)

private def box27686_29_gram2084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2082_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b352b732b281b7a8b39852b6b175b26598a387a3b573b2738273b792ba818741a34192a0a490a9409740b7a8b398b19852b6b1a5b265917498a397a387a3b2a392a390a38193a983b573a273a073ba81b7818741a341a490a940b7a8b398b198917498a397a390a3b1938193ba83a9839173a0738471a341a490a940b398917498a397a390a387938493a9839873a9409740981087a390a380a3a983927352732173a0735371a34140313270914375a1a47143717031))).map Grid.toRows)
private def box27686_29_gram2084_run0 : Option (Grid 12) := box27686_29_gram2084_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2084_run0_eq : (box27686_29_gram2082_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b352b732b281b7a8b39852b6b175b26598a387a3b573b2738273b792ba818741a34192a0a490a9409740b7a8b398b19852b6b1a5b265917498a397a387a3b2a392a390a38193a983b573a273a073ba81b7818741a341a490a940b7a8b398b198917498a397a390a3b1938193ba83a9839173a0738471a341a490a940b398917498a397a390a387938493a9839873a9409740981087a390a380a3a983927352732173a0735371a34140313270914375a1a47143717031)) = box27686_29_gram2084_run0 := by decide +kernel

private def box27686_29_gram2084_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2084_run0.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b352b732b281b7a8b39852b6b175b26598a387a3b573b2738273b792ba818741a34192a0a490a9409740b7a8b398b19852b6b1a5b265917498a397a387a3b2a392a390a38193a983b573a273a073ba81b7818741a341a490a940b7a8b398b198917498a397a390a3b1938193ba83a9839173a0738471))).map Grid.toRows)
private def box27686_29_gram2084_run32 : Option (Grid 12) := box27686_29_gram2084_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2084_run32_eq : (box27686_29_gram2084_run0.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b352b732b281b7a8b39852b6b175b26598a387a3b573b2738273b792ba818741a34192a0a490a9409740b7a8b398b19852b6b1a5b265917498a397a387a3b2a392a390a38193a983b573a273a073ba81b7818741a341a490a940b7a8b398b198917498a397a390a3b1938193ba83a9839173a0738471)) = box27686_29_gram2084_run32 := by decide +kernel

private def box27686_29_gram2084_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2084_run32.bind (run row27686Orientation.signs 31 0x52b6b265b573b273b352b732b281b7a8b39852b6b175b26598a387a3b573b2738273b792ba818741a34192a0a490a9409740b7a8b398b19852b6b1a5b265))).map Grid.toRows)
private def box27686_29_gram2084_run64 : Option (Grid 12) := box27686_29_gram2084_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2084_run64_eq : (box27686_29_gram2084_run32.bind (run row27686Orientation.signs 31 0x52b6b265b573b273b352b732b281b7a8b39852b6b175b26598a387a3b573b2738273b792ba818741a34192a0a490a9409740b7a8b398b19852b6b1a5b265)) = box27686_29_gram2084_run64 := by decide +kernel

private theorem box27686_29_gram2084_run : box27686_29_gram2082_right.bind (run row27686Orientation.signs 95 0x52b6b265b573b273b352b732b281b7a8b39852b6b175b26598a387a3b573b2738273b792ba818741a34192a0a490a9409740b7a8b398b19852b6b1a5b265917498a397a387a3b2a392a390a38193a983b573a273a073ba81b7818741a341a490a940b7a8b398b198917498a397a390a3b1938193ba83a9839173a0738471a341a490a940b398917498a397a390a387938493a9839873a9409740981087a390a380a3a983927352732173a0735371a34140313270914375a1a47143717031) = box27686_29_gram2084_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0x52b6b265b573b273b352b732b281b7a8b39852b6b175b26598a387a3b573b2738273b792ba818741a34192a0a490a9409740b7a8b398b19852b6b1a5b265917498a397a387a3b2a392a390a38193a983b573a273a073ba81b7818741a341a490a940b7a8b398b198917498a397a390a3b1938193ba83a9839173a0738471a341a490a940b398917498a397a390a387938493a9839873a9409740981087a390a380a3a983927352732173a0735371a34140313270914375a1a47143717031 box27686_29_gram2084_run0_eq (run_from_eq row27686Orientation.signs 32 31 0x52b6b265b573b273b352b732b281b7a8b39852b6b175b26598a387a3b573b2738273b792ba818741a34192a0a490a9409740b7a8b398b19852b6b1a5b265917498a397a387a3b2a392a390a38193a983b573a273a073ba81b7818741a341a490a940b7a8b398b198917498a397a390a3b1938193ba83a9839173a0738471 box27686_29_gram2084_run32_eq (box27686_29_gram2084_run64_eq))

def box27686_29_gram2084 : Tree 12 := .close 95 0x52b6b265b573b273b352b732b281b7a8b39852b6b175b26598a387a3b573b2738273b792ba818741a34192a0a490a9409740b7a8b398b19852b6b1a5b265917498a397a387a3b2a392a390a38193a983b573a273a073ba81b7818741a341a490a940b7a8b398b198917498a397a390a3b1938193ba83a9839173a0738471a341a490a940b398917498a397a390a387938493a9839873a9409740981087a390a380a3a983927352732173a0735371a34140313270914375a1a47143717031
private theorem box27686_29_gram2084_checked : box27686_29_gram2084.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2082_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2084_run (by decide +kernel)

def box27686_29_gram2082 : Tree 12 := .split 8 0x98a387a3a341a940a073a471a051a341 1 7 (-106542349293527) box27686_29_gram2083 box27686_29_gram2084
private theorem box27686_29_gram2082_checked : box27686_29_gram2082.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2078_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2082_run box27686_29_gram2082_left_eq box27686_29_gram2082_right_eq box27686_29_gram2083_checked box27686_29_gram2084_checked

def box27686_29_gram2078 : Tree 12 := .split 4 0x4031507343717031 1 10 (130578416770589) box27686_29_gram2079 box27686_29_gram2082
private theorem box27686_29_gram2078_checked : box27686_29_gram2078.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2077_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2078_run box27686_29_gram2078_left_eq box27686_29_gram2078_right_eq box27686_29_gram2079_checked box27686_29_gram2082_checked

private def box27686_29_gram2085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2077_right.bind (run row27686Orientation.signs 5 0x97404031507343717031))).map Grid.toRows)
private def box27686_29_gram2085_run0 : Option (Grid 12) := box27686_29_gram2085_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2085_run0_eq : (box27686_29_gram2077_right.bind (run row27686Orientation.signs 5 0x97404031507343717031)) = box27686_29_gram2085_run0 := by decide +kernel

private theorem box27686_29_gram2085_run : box27686_29_gram2077_right.bind (run row27686Orientation.signs 5 0x97404031507343717031) = box27686_29_gram2085_run0 :=
  box27686_29_gram2085_run0_eq

private def box27686_29_gram2085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2085_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram2085_left : Option (Grid 12) := box27686_29_gram2085_leftRows.map Grid.ofRows
private theorem box27686_29_gram2085_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2085_run0 0 0 1 10 (130578416770589) false = box27686_29_gram2085_left := by decide +kernel

private def box27686_29_gram2085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2085_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram2085_right : Option (Grid 12) := box27686_29_gram2085_rightRows.map Grid.ofRows
private theorem box27686_29_gram2085_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2085_run0 0 0 1 10 (130578416770589) true = box27686_29_gram2085_right := by decide +kernel

private def box27686_29_gram2086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2085_left.bind (run row27686Orientation.signs 26 0x973171949174978387a181939173917498a3a9839783987398a0a940984084a787a38493a983a0738073a34187a3a471a051a341))).map Grid.toRows)
private def box27686_29_gram2086_run0 : Option (Grid 12) := box27686_29_gram2086_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2086_run0_eq : (box27686_29_gram2085_left.bind (run row27686Orientation.signs 26 0x973171949174978387a181939173917498a3a9839783987398a0a940984084a787a38493a983a0738073a34187a3a471a051a341)) = box27686_29_gram2086_run0 := by decide +kernel

private theorem box27686_29_gram2086_run : box27686_29_gram2085_left.bind (run row27686Orientation.signs 26 0x973171949174978387a181939173917498a3a9839783987398a0a940984084a787a38493a983a0738073a34187a3a471a051a341) = box27686_29_gram2086_run0 :=
  box27686_29_gram2086_run0_eq

def box27686_29_gram2086 : Tree 12 := .close 26 0x973171949174978387a181939173917498a3a9839783987398a0a940984084a787a38493a983a0738073a34187a3a471a051a341
private theorem box27686_29_gram2086_checked : box27686_29_gram2086.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2085_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2086_run (by decide +kernel)

private def box27686_29_gram2087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2085_right.bind (run row27686Orientation.signs 5 0x98a387a3a940a051a341))).map Grid.toRows)
private def box27686_29_gram2087_run0 : Option (Grid 12) := box27686_29_gram2087_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2087_run0_eq : (box27686_29_gram2085_right.bind (run row27686Orientation.signs 5 0x98a387a3a940a051a341)) = box27686_29_gram2087_run0 := by decide +kernel

private theorem box27686_29_gram2087_run : box27686_29_gram2085_right.bind (run row27686Orientation.signs 5 0x98a387a3a940a051a341) = box27686_29_gram2087_run0 :=
  box27686_29_gram2087_run0_eq

private def box27686_29_gram2087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2087_run0 0 0 1 7 (-106542349293527) false).map Grid.toRows)
private def box27686_29_gram2087_left : Option (Grid 12) := box27686_29_gram2087_leftRows.map Grid.ofRows
private theorem box27686_29_gram2087_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2087_run0 0 0 1 7 (-106542349293527) false = box27686_29_gram2087_left := by decide +kernel

private def box27686_29_gram2087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2087_run0 0 0 1 7 (-106542349293527) true).map Grid.toRows)
private def box27686_29_gram2087_right : Option (Grid 12) := box27686_29_gram2087_rightRows.map Grid.ofRows
private theorem box27686_29_gram2087_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2087_run0 0 0 1 7 (-106542349293527) true = box27686_29_gram2087_right := by decide +kernel

private def box27686_29_gram2088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2087_left.bind (run row27686Orientation.signs 14 0xa09490a3a983a34198a0a940984084a78493a0738073a47143717031))).map Grid.toRows)
private def box27686_29_gram2088_run0 : Option (Grid 12) := box27686_29_gram2088_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2088_run0_eq : (box27686_29_gram2087_left.bind (run row27686Orientation.signs 14 0xa09490a3a983a34198a0a940984084a78493a0738073a47143717031)) = box27686_29_gram2088_run0 := by decide +kernel

private theorem box27686_29_gram2088_run : box27686_29_gram2087_left.bind (run row27686Orientation.signs 14 0xa09490a3a983a34198a0a940984084a78493a0738073a47143717031) = box27686_29_gram2088_run0 :=
  box27686_29_gram2088_run0_eq

def box27686_29_gram2088 : Tree 12 := .close 14 0xa09490a3a983a34198a0a940984084a78493a0738073a47143717031
private theorem box27686_29_gram2088_checked : box27686_29_gram2088.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2087_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2088_run (by decide +kernel)

private def box27686_29_gram2089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2087_right.bind (run row27686Orientation.signs 26 0x93a8a94098a3a983a0739031a9409174978398739173984097a387a3a983a34140319840974084a78493a0738073a47143717031))).map Grid.toRows)
private def box27686_29_gram2089_run0 : Option (Grid 12) := box27686_29_gram2089_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2089_run0_eq : (box27686_29_gram2087_right.bind (run row27686Orientation.signs 26 0x93a8a94098a3a983a0739031a9409174978398739173984097a387a3a983a34140319840974084a78493a0738073a47143717031)) = box27686_29_gram2089_run0 := by decide +kernel

private theorem box27686_29_gram2089_run : box27686_29_gram2087_right.bind (run row27686Orientation.signs 26 0x93a8a94098a3a983a0739031a9409174978398739173984097a387a3a983a34140319840974084a78493a0738073a47143717031) = box27686_29_gram2089_run0 :=
  box27686_29_gram2089_run0_eq

def box27686_29_gram2089 : Tree 12 := .close 26 0x93a8a94098a3a983a0739031a9409174978398739173984097a387a3a983a34140319840974084a78493a0738073a47143717031
private theorem box27686_29_gram2089_checked : box27686_29_gram2089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2087_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2089_run (by decide +kernel)

def box27686_29_gram2087 : Tree 12 := .split 5 0x98a387a3a940a051a341 1 7 (-106542349293527) box27686_29_gram2088 box27686_29_gram2089
private theorem box27686_29_gram2087_checked : box27686_29_gram2087.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2085_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2087_run box27686_29_gram2087_left_eq box27686_29_gram2087_right_eq box27686_29_gram2088_checked box27686_29_gram2089_checked

def box27686_29_gram2085 : Tree 12 := .split 5 0x97404031507343717031 1 10 (130578416770589) box27686_29_gram2086 box27686_29_gram2087
private theorem box27686_29_gram2085_checked : box27686_29_gram2085.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2077_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2085_run box27686_29_gram2085_left_eq box27686_29_gram2085_right_eq box27686_29_gram2086_checked box27686_29_gram2087_checked

def box27686_29_gram2077 : Tree 12 := .split 4 0x9741917375a1a471 3 7 (33128308897353) box27686_29_gram2078 box27686_29_gram2085
theorem box27686_29_gram2077_checked : box27686_29_gram2077.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2076_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2077_run box27686_29_gram2077_left_eq box27686_29_gram2077_right_eq box27686_29_gram2078_checked box27686_29_gram2085_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
