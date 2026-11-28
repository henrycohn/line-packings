module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram1939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1938_left.bind (run row27686Orientation.signs 4 0x9741917375a1a471))).map Grid.toRows)
private def box27686_28_gram1939_run0 : Option (Grid 12) := box27686_28_gram1939_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1939_run0_eq : (box27686_28_gram1938_left.bind (run row27686Orientation.signs 4 0x9741917375a1a471)) = box27686_28_gram1939_run0 := by decide +kernel

private theorem box27686_28_gram1939_run : box27686_28_gram1938_left.bind (run row27686Orientation.signs 4 0x9741917375a1a471) = box27686_28_gram1939_run0 :=
  box27686_28_gram1939_run0_eq

private def box27686_28_gram1939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1939_run0 0 0 3 7 (32717475763326) false).map Grid.toRows)
private def box27686_28_gram1939_left : Option (Grid 12) := box27686_28_gram1939_leftRows.map Grid.ofRows
private theorem box27686_28_gram1939_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1939_run0 0 0 3 7 (32717475763326) false = box27686_28_gram1939_left := by decide +kernel

private def box27686_28_gram1939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1939_run0 0 0 3 7 (32717475763326) true).map Grid.toRows)
private def box27686_28_gram1939_right : Option (Grid 12) := box27686_28_gram1939_rightRows.map Grid.ofRows
private theorem box27686_28_gram1939_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1939_run0 0 0 3 7 (32717475763326) true = box27686_28_gram1939_right := by decide +kernel

private def box27686_28_gram1940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1939_left.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_28_gram1940_run0 : Option (Grid 12) := box27686_28_gram1940_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1940_run0_eq : (box27686_28_gram1939_left.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_28_gram1940_run0 := by decide +kernel

private theorem box27686_28_gram1940_run : box27686_28_gram1939_left.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_28_gram1940_run0 :=
  box27686_28_gram1940_run0_eq

private def box27686_28_gram1940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1940_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram1940_left : Option (Grid 12) := box27686_28_gram1940_leftRows.map Grid.ofRows
private theorem box27686_28_gram1940_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1940_run0 0 0 1 10 (130234429369519) false = box27686_28_gram1940_left := by decide +kernel

private def box27686_28_gram1940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1940_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram1940_right : Option (Grid 12) := box27686_28_gram1940_rightRows.map Grid.ofRows
private theorem box27686_28_gram1940_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1940_run0 0 0 1 10 (130234429369519) true = box27686_28_gram1940_right := by decide +kernel

private def box27686_28_gram1941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1940_left.bind (run row27686Orientation.signs 18 0x9173a341a4909174a983978398a098408493a9838073a94084a787a3a073a341a471a051))).map Grid.toRows)
private def box27686_28_gram1941_run0 : Option (Grid 12) := box27686_28_gram1941_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1941_run0_eq : (box27686_28_gram1940_left.bind (run row27686Orientation.signs 18 0x9173a341a4909174a983978398a098408493a9838073a94084a787a3a073a341a471a051)) = box27686_28_gram1941_run0 := by decide +kernel

private theorem box27686_28_gram1941_run : box27686_28_gram1940_left.bind (run row27686Orientation.signs 18 0x9173a341a4909174a983978398a098408493a9838073a94084a787a3a073a341a471a051) = box27686_28_gram1941_run0 :=
  box27686_28_gram1941_run0_eq

private def box27686_28_gram1941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1941_run0 0 0 1 7 (-106539228433173) false).map Grid.toRows)
private def box27686_28_gram1941_left : Option (Grid 12) := box27686_28_gram1941_leftRows.map Grid.ofRows
private theorem box27686_28_gram1941_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1941_run0 0 0 1 7 (-106539228433173) false = box27686_28_gram1941_left := by decide +kernel

private def box27686_28_gram1941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1941_run0 0 0 1 7 (-106539228433173) true).map Grid.toRows)
private def box27686_28_gram1941_right : Option (Grid 12) := box27686_28_gram1941_rightRows.map Grid.ofRows
private theorem box27686_28_gram1941_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1941_run0 0 0 1 7 (-106539228433173) true = box27686_28_gram1941_right := by decide +kernel

private def box27686_28_gram1942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1941_left.bind (run row27686Orientation.signs 7 0xa094a9839073a471a37197417031))).map Grid.toRows)
private def box27686_28_gram1942_run0 : Option (Grid 12) := box27686_28_gram1942_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1942_run0_eq : (box27686_28_gram1941_left.bind (run row27686Orientation.signs 7 0xa094a9839073a471a37197417031)) = box27686_28_gram1942_run0 := by decide +kernel

private theorem box27686_28_gram1942_run : box27686_28_gram1941_left.bind (run row27686Orientation.signs 7 0xa094a9839073a471a37197417031) = box27686_28_gram1942_run0 :=
  box27686_28_gram1942_run0_eq

def box27686_28_gram1942 : Tree 12 := .close 7 0xa094a9839073a471a37197417031
private theorem box27686_28_gram1942_checked : box27686_28_gram1942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1941_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1942_run (by decide +kernel)

private def box27686_28_gram1943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1941_right.bind (run row27686Orientation.signs 5 0xa094a983a341a4714371))).map Grid.toRows)
private def box27686_28_gram1943_run0 : Option (Grid 12) := box27686_28_gram1943_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1943_run0_eq : (box27686_28_gram1941_right.bind (run row27686Orientation.signs 5 0xa094a983a341a4714371)) = box27686_28_gram1943_run0 := by decide +kernel

private theorem box27686_28_gram1943_run : box27686_28_gram1941_right.bind (run row27686Orientation.signs 5 0xa094a983a341a4714371) = box27686_28_gram1943_run0 :=
  box27686_28_gram1943_run0_eq

def box27686_28_gram1943 : Tree 12 := .close 5 0xa094a983a341a4714371
private theorem box27686_28_gram1943_checked : box27686_28_gram1943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1941_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1943_run (by decide +kernel)

def box27686_28_gram1941 : Tree 12 := .split 18 0x9173a341a4909174a983978398a098408493a9838073a94084a787a3a073a341a471a051 1 7 (-106539228433173) box27686_28_gram1942 box27686_28_gram1943
private theorem box27686_28_gram1941_checked : box27686_28_gram1941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1940_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1941_run box27686_28_gram1941_left_eq box27686_28_gram1941_right_eq box27686_28_gram1942_checked box27686_28_gram1943_checked

private def box27686_28_gram1944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1940_right.bind (run row27686Orientation.signs 6 0x98a387a3a341a940a471a051))).map Grid.toRows)
private def box27686_28_gram1944_run0 : Option (Grid 12) := box27686_28_gram1944_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1944_run0_eq : (box27686_28_gram1940_right.bind (run row27686Orientation.signs 6 0x98a387a3a341a940a471a051)) = box27686_28_gram1944_run0 := by decide +kernel

private theorem box27686_28_gram1944_run : box27686_28_gram1940_right.bind (run row27686Orientation.signs 6 0x98a387a3a341a940a471a051) = box27686_28_gram1944_run0 :=
  box27686_28_gram1944_run0_eq

private def box27686_28_gram1944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1944_run0 0 0 1 7 (-106539228433173) false).map Grid.toRows)
private def box27686_28_gram1944_left : Option (Grid 12) := box27686_28_gram1944_leftRows.map Grid.ofRows
private theorem box27686_28_gram1944_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1944_run0 0 0 1 7 (-106539228433173) false = box27686_28_gram1944_left := by decide +kernel

private def box27686_28_gram1944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1944_run0 0 0 1 7 (-106539228433173) true).map Grid.toRows)
private def box27686_28_gram1944_right : Option (Grid 12) := box27686_28_gram1944_rightRows.map Grid.ofRows
private theorem box27686_28_gram1944_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1944_run0 0 0 1 7 (-106539228433173) true = box27686_28_gram1944_right := by decide +kernel

private def box27686_28_gram1945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1944_left.bind (run row27686Orientation.signs 16 0xa09490a3a983a3414031a940984084a787a38493a0738073a471a37143717031))).map Grid.toRows)
private def box27686_28_gram1945_run0 : Option (Grid 12) := box27686_28_gram1945_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1945_run0_eq : (box27686_28_gram1944_left.bind (run row27686Orientation.signs 16 0xa09490a3a983a3414031a940984084a787a38493a0738073a471a37143717031)) = box27686_28_gram1945_run0 := by decide +kernel

private theorem box27686_28_gram1945_run : box27686_28_gram1944_left.bind (run row27686Orientation.signs 16 0xa09490a3a983a3414031a940984084a787a38493a0738073a471a37143717031) = box27686_28_gram1945_run0 :=
  box27686_28_gram1945_run0_eq

def box27686_28_gram1945 : Tree 12 := .close 16 0xa09490a3a983a3414031a940984084a787a38493a0738073a471a37143717031
private theorem box27686_28_gram1945_checked : box27686_28_gram1945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1944_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1945_run (by decide +kernel)

private def box27686_28_gram1946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1944_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b281b398b19852b6b1a5b26598a3b7a3b2a38193b57382739173ba81b7818741a940b7a8b398b198917498a397a387a390a3b1938193ba83a983a2739173a073a341a490a940b39884a7917498a390a387938493a98397839873a9409840974084a787a390a380a3a98352732173a0735371a34140313270a940a07375a1a47143717031))).map Grid.toRows)
private def box27686_28_gram1946_run0 : Option (Grid 12) := box27686_28_gram1946_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1946_run0_eq : (box27686_28_gram1944_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b281b398b19852b6b1a5b26598a3b7a3b2a38193b57382739173ba81b7818741a940b7a8b398b198917498a397a387a390a3b1938193ba83a983a2739173a073a341a490a940b39884a7917498a390a387938493a98397839873a9409840974084a787a390a380a3a98352732173a0735371a34140313270a940a07375a1a47143717031)) = box27686_28_gram1946_run0 := by decide +kernel

private def box27686_28_gram1946_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1946_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b281b398b19852b6b1a5b26598a3b7a3b2a38193b57382739173ba81b7818741a940b7a8b398b198917498a397a387a390a3b1938193ba83a983a2739173a073a341a490))).map Grid.toRows)
private def box27686_28_gram1946_run32 : Option (Grid 12) := box27686_28_gram1946_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1946_run32_eq : (box27686_28_gram1946_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b281b398b19852b6b1a5b26598a3b7a3b2a38193b57382739173ba81b7818741a940b7a8b398b198917498a397a387a390a3b1938193ba83a983a2739173a073a341a490)) = box27686_28_gram1946_run32 := by decide +kernel

private def box27686_28_gram1946_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1946_run32.bind (run row27686Orientation.signs 8 0xb265b573b273b753b562b732b281b398))).map Grid.toRows)
private def box27686_28_gram1946_run64 : Option (Grid 12) := box27686_28_gram1946_run64Rows.map Grid.ofRows
private theorem box27686_28_gram1946_run64_eq : (box27686_28_gram1946_run32.bind (run row27686Orientation.signs 8 0xb265b573b273b753b562b732b281b398)) = box27686_28_gram1946_run64 := by decide +kernel

private theorem box27686_28_gram1946_run : box27686_28_gram1944_right.bind (run row27686Orientation.signs 72 0xb265b573b273b753b562b732b281b398b19852b6b1a5b26598a3b7a3b2a38193b57382739173ba81b7818741a940b7a8b398b198917498a397a387a390a3b1938193ba83a983a2739173a073a341a490a940b39884a7917498a390a387938493a98397839873a9409840974084a787a390a380a3a98352732173a0735371a34140313270a940a07375a1a47143717031) = box27686_28_gram1946_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0xb265b573b273b753b562b732b281b398b19852b6b1a5b26598a3b7a3b2a38193b57382739173ba81b7818741a940b7a8b398b198917498a397a387a390a3b1938193ba83a983a2739173a073a341a490a940b39884a7917498a390a387938493a98397839873a9409840974084a787a390a380a3a98352732173a0735371a34140313270a940a07375a1a47143717031 box27686_28_gram1946_run0_eq (run_from_eq row27686Orientation.signs 32 8 0xb265b573b273b753b562b732b281b398b19852b6b1a5b26598a3b7a3b2a38193b57382739173ba81b7818741a940b7a8b398b198917498a397a387a390a3b1938193ba83a983a2739173a073a341a490 box27686_28_gram1946_run32_eq (box27686_28_gram1946_run64_eq))

def box27686_28_gram1946 : Tree 12 := .close 72 0xb265b573b273b753b562b732b281b398b19852b6b1a5b26598a3b7a3b2a38193b57382739173ba81b7818741a940b7a8b398b198917498a397a387a390a3b1938193ba83a983a2739173a073a341a490a940b39884a7917498a390a387938493a98397839873a9409840974084a787a390a380a3a98352732173a0735371a34140313270a940a07375a1a47143717031
private theorem box27686_28_gram1946_checked : box27686_28_gram1946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1944_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1946_run (by decide +kernel)

def box27686_28_gram1944 : Tree 12 := .split 6 0x98a387a3a341a940a471a051 1 7 (-106539228433173) box27686_28_gram1945 box27686_28_gram1946
private theorem box27686_28_gram1944_checked : box27686_28_gram1944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1940_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1944_run box27686_28_gram1944_left_eq box27686_28_gram1944_right_eq box27686_28_gram1945_checked box27686_28_gram1946_checked

def box27686_28_gram1940 : Tree 12 := .split 4 0x4031507343717031 1 10 (130234429369519) box27686_28_gram1941 box27686_28_gram1944
private theorem box27686_28_gram1940_checked : box27686_28_gram1940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1939_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1940_run box27686_28_gram1940_left_eq box27686_28_gram1940_right_eq box27686_28_gram1941_checked box27686_28_gram1944_checked

private def box27686_28_gram1947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1939_right.bind (run row27686Orientation.signs 5 0x97404031507343717031))).map Grid.toRows)
private def box27686_28_gram1947_run0 : Option (Grid 12) := box27686_28_gram1947_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1947_run0_eq : (box27686_28_gram1939_right.bind (run row27686Orientation.signs 5 0x97404031507343717031)) = box27686_28_gram1947_run0 := by decide +kernel

private theorem box27686_28_gram1947_run : box27686_28_gram1939_right.bind (run row27686Orientation.signs 5 0x97404031507343717031) = box27686_28_gram1947_run0 :=
  box27686_28_gram1947_run0_eq

private def box27686_28_gram1947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1947_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram1947_left : Option (Grid 12) := box27686_28_gram1947_leftRows.map Grid.ofRows
private theorem box27686_28_gram1947_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1947_run0 0 0 1 10 (130234429369519) false = box27686_28_gram1947_left := by decide +kernel

private def box27686_28_gram1947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1947_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram1947_right : Option (Grid 12) := box27686_28_gram1947_rightRows.map Grid.ofRows
private theorem box27686_28_gram1947_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1947_run0 0 0 1 10 (130234429369519) true = box27686_28_gram1947_right := by decide +kernel

private def box27686_28_gram1948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1947_left.bind (run row27686Orientation.signs 22 0x981091749783807387a18193917391749783987398a087a3a983a07380739871a341a94087a3a471a051a341))).map Grid.toRows)
private def box27686_28_gram1948_run0 : Option (Grid 12) := box27686_28_gram1948_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1948_run0_eq : (box27686_28_gram1947_left.bind (run row27686Orientation.signs 22 0x981091749783807387a18193917391749783987398a087a3a983a07380739871a341a94087a3a471a051a341)) = box27686_28_gram1948_run0 := by decide +kernel

private theorem box27686_28_gram1948_run : box27686_28_gram1947_left.bind (run row27686Orientation.signs 22 0x981091749783807387a18193917391749783987398a087a3a983a07380739871a341a94087a3a471a051a341) = box27686_28_gram1948_run0 :=
  box27686_28_gram1948_run0_eq

def box27686_28_gram1948 : Tree 12 := .close 22 0x981091749783807387a18193917391749783987398a087a3a983a07380739871a341a94087a3a471a051a341
private theorem box27686_28_gram1948_checked : box27686_28_gram1948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1947_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1948_run (by decide +kernel)

private def box27686_28_gram1949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1947_right.bind (run row27686Orientation.signs 12 0x984084a798a387a384938073a341a94087a3a471a051a341))).map Grid.toRows)
private def box27686_28_gram1949_run0 : Option (Grid 12) := box27686_28_gram1949_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1949_run0_eq : (box27686_28_gram1947_right.bind (run row27686Orientation.signs 12 0x984084a798a387a384938073a341a94087a3a471a051a341)) = box27686_28_gram1949_run0 := by decide +kernel

private theorem box27686_28_gram1949_run : box27686_28_gram1947_right.bind (run row27686Orientation.signs 12 0x984084a798a387a384938073a341a94087a3a471a051a341) = box27686_28_gram1949_run0 :=
  box27686_28_gram1949_run0_eq

private def box27686_28_gram1949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1949_run0 0 0 1 7 (-106539228433173) false).map Grid.toRows)
private def box27686_28_gram1949_left : Option (Grid 12) := box27686_28_gram1949_leftRows.map Grid.ofRows
private theorem box27686_28_gram1949_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1949_run0 0 0 1 7 (-106539228433173) false = box27686_28_gram1949_left := by decide +kernel

private def box27686_28_gram1949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1949_run0 0 0 1 7 (-106539228433173) true).map Grid.toRows)
private def box27686_28_gram1949_right : Option (Grid 12) := box27686_28_gram1949_rightRows.map Grid.ofRows
private theorem box27686_28_gram1949_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1949_run0 0 0 1 7 (-106539228433173) true = box27686_28_gram1949_right := by decide +kernel

private def box27686_28_gram1950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1949_left.bind (run row27686Orientation.signs 10 0xa094a983a34198a0a940a0738073a47143717031))).map Grid.toRows)
private def box27686_28_gram1950_run0 : Option (Grid 12) := box27686_28_gram1950_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1950_run0_eq : (box27686_28_gram1949_left.bind (run row27686Orientation.signs 10 0xa094a983a34198a0a940a0738073a47143717031)) = box27686_28_gram1950_run0 := by decide +kernel

private theorem box27686_28_gram1950_run : box27686_28_gram1949_left.bind (run row27686Orientation.signs 10 0xa094a983a34198a0a940a0738073a47143717031) = box27686_28_gram1950_run0 :=
  box27686_28_gram1950_run0_eq

def box27686_28_gram1950 : Tree 12 := .close 10 0xa094a983a34198a0a940a0738073a47143717031
private theorem box27686_28_gram1950_checked : box27686_28_gram1950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1949_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1950_run (by decide +kernel)

private def box27686_28_gram1951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1949_right.bind (run row27686Orientation.signs 18 0x93a898a3a9839873a9409740981090a380a3a983a073a3414031a9409143a47143717031))).map Grid.toRows)
private def box27686_28_gram1951_run0 : Option (Grid 12) := box27686_28_gram1951_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1951_run0_eq : (box27686_28_gram1949_right.bind (run row27686Orientation.signs 18 0x93a898a3a9839873a9409740981090a380a3a983a073a3414031a9409143a47143717031)) = box27686_28_gram1951_run0 := by decide +kernel

private theorem box27686_28_gram1951_run : box27686_28_gram1949_right.bind (run row27686Orientation.signs 18 0x93a898a3a9839873a9409740981090a380a3a983a073a3414031a9409143a47143717031) = box27686_28_gram1951_run0 :=
  box27686_28_gram1951_run0_eq

def box27686_28_gram1951 : Tree 12 := .close 18 0x93a898a3a9839873a9409740981090a380a3a983a073a3414031a9409143a47143717031
private theorem box27686_28_gram1951_checked : box27686_28_gram1951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1949_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1951_run (by decide +kernel)

def box27686_28_gram1949 : Tree 12 := .split 12 0x984084a798a387a384938073a341a94087a3a471a051a341 1 7 (-106539228433173) box27686_28_gram1950 box27686_28_gram1951
private theorem box27686_28_gram1949_checked : box27686_28_gram1949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1947_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1949_run box27686_28_gram1949_left_eq box27686_28_gram1949_right_eq box27686_28_gram1950_checked box27686_28_gram1951_checked

def box27686_28_gram1947 : Tree 12 := .split 5 0x97404031507343717031 1 10 (130234429369519) box27686_28_gram1948 box27686_28_gram1949
private theorem box27686_28_gram1947_checked : box27686_28_gram1947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1939_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1947_run box27686_28_gram1947_left_eq box27686_28_gram1947_right_eq box27686_28_gram1948_checked box27686_28_gram1949_checked

def box27686_28_gram1939 : Tree 12 := .split 4 0x9741917375a1a471 3 7 (32717475763326) box27686_28_gram1940 box27686_28_gram1947
theorem box27686_28_gram1939_checked : box27686_28_gram1939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1938_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1939_run box27686_28_gram1939_left_eq box27686_28_gram1939_right_eq box27686_28_gram1940_checked box27686_28_gram1947_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
