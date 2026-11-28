module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram1930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1929_left.bind (run row27686Orientation.signs 4 0xa9419741917375a1))).map Grid.toRows)
private def box27686_27_gram1930_run0 : Option (Grid 12) := box27686_27_gram1930_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1930_run0_eq : (box27686_27_gram1929_left.bind (run row27686Orientation.signs 4 0xa9419741917375a1)) = box27686_27_gram1930_run0 := by decide +kernel

private theorem box27686_27_gram1930_run : box27686_27_gram1929_left.bind (run row27686Orientation.signs 4 0xa9419741917375a1) = box27686_27_gram1930_run0 :=
  box27686_27_gram1930_run0_eq

private def box27686_27_gram1930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1930_run0 0 0 3 7 (55861298599161) false).map Grid.toRows)
private def box27686_27_gram1930_left : Option (Grid 12) := box27686_27_gram1930_leftRows.map Grid.ofRows
private theorem box27686_27_gram1930_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1930_run0 0 0 3 7 (55861298599161) false = box27686_27_gram1930_left := by decide +kernel

private def box27686_27_gram1930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1930_run0 0 0 3 7 (55861298599161) true).map Grid.toRows)
private def box27686_27_gram1930_right : Option (Grid 12) := box27686_27_gram1930_rightRows.map Grid.ofRows
private theorem box27686_27_gram1930_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1930_run0 0 0 3 7 (55861298599161) true = box27686_27_gram1930_right := by decide +kernel

private def box27686_27_gram1931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1930_left.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_27_gram1931_run0 : Option (Grid 12) := box27686_27_gram1931_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1931_run0_eq : (box27686_27_gram1930_left.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_27_gram1931_run0 := by decide +kernel

private theorem box27686_27_gram1931_run : box27686_27_gram1930_left.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_27_gram1931_run0 :=
  box27686_27_gram1931_run0_eq

private def box27686_27_gram1931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1931_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram1931_left : Option (Grid 12) := box27686_27_gram1931_leftRows.map Grid.ofRows
private theorem box27686_27_gram1931_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1931_run0 0 0 1 10 (129890654105473) false = box27686_27_gram1931_left := by decide +kernel

private def box27686_27_gram1931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1931_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram1931_right : Option (Grid 12) := box27686_27_gram1931_rightRows.map Grid.ofRows
private theorem box27686_27_gram1931_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1931_run0 0 0 1 10 (129890654105473) true = box27686_27_gram1931_right := by decide +kernel

private def box27686_27_gram1932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1931_left.bind (run row27686Orientation.signs 31 0x91749783917387a181939783917387a191748193978398739173917497a387a3a983a341a490a98398a09830a9838073a940974087a3a073a341a471a051))).map Grid.toRows)
private def box27686_27_gram1932_run0 : Option (Grid 12) := box27686_27_gram1932_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1932_run0_eq : (box27686_27_gram1931_left.bind (run row27686Orientation.signs 31 0x91749783917387a181939783917387a191748193978398739173917497a387a3a983a341a490a98398a09830a9838073a940974087a3a073a341a471a051)) = box27686_27_gram1932_run0 := by decide +kernel

private theorem box27686_27_gram1932_run : box27686_27_gram1931_left.bind (run row27686Orientation.signs 31 0x91749783917387a181939783917387a191748193978398739173917497a387a3a983a341a490a98398a09830a9838073a940974087a3a073a341a471a051) = box27686_27_gram1932_run0 :=
  box27686_27_gram1932_run0_eq

def box27686_27_gram1932 : Tree 12 := .close 31 0x91749783917387a181939783917387a191748193978398739173917497a387a3a983a341a490a98398a09830a9838073a940974087a3a073a341a471a051
private theorem box27686_27_gram1932_checked : box27686_27_gram1932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1931_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1932_run (by decide +kernel)

private def box27686_27_gram1933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1931_right.bind (run row27686Orientation.signs 5 0x87a3a34175a1a471a051))).map Grid.toRows)
private def box27686_27_gram1933_run0 : Option (Grid 12) := box27686_27_gram1933_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1933_run0_eq : (box27686_27_gram1931_right.bind (run row27686Orientation.signs 5 0x87a3a34175a1a471a051)) = box27686_27_gram1933_run0 := by decide +kernel

private theorem box27686_27_gram1933_run : box27686_27_gram1931_right.bind (run row27686Orientation.signs 5 0x87a3a34175a1a471a051) = box27686_27_gram1933_run0 :=
  box27686_27_gram1933_run0_eq

private def box27686_27_gram1933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1933_run0 0 0 1 7 (-106535309679835) false).map Grid.toRows)
private def box27686_27_gram1933_left : Option (Grid 12) := box27686_27_gram1933_leftRows.map Grid.ofRows
private theorem box27686_27_gram1933_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1933_run0 0 0 1 7 (-106535309679835) false = box27686_27_gram1933_left := by decide +kernel

private def box27686_27_gram1933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1933_run0 0 0 1 7 (-106535309679835) true).map Grid.toRows)
private def box27686_27_gram1933_right : Option (Grid 12) := box27686_27_gram1933_rightRows.map Grid.ofRows
private theorem box27686_27_gram1933_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1933_run0 0 0 1 7 (-106535309679835) true = box27686_27_gram1933_right := by decide +kernel

private def box27686_27_gram1934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1933_left.bind (run row27686Orientation.signs 19 0x40a990a3a983a073a34198a0a940984084a7a3758493a073807375a1a4715371437175317031))).map Grid.toRows)
private def box27686_27_gram1934_run0 : Option (Grid 12) := box27686_27_gram1934_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1934_run0_eq : (box27686_27_gram1933_left.bind (run row27686Orientation.signs 19 0x40a990a3a983a073a34198a0a940984084a7a3758493a073807375a1a4715371437175317031)) = box27686_27_gram1934_run0 := by decide +kernel

private theorem box27686_27_gram1934_run : box27686_27_gram1933_left.bind (run row27686Orientation.signs 19 0x40a990a3a983a073a34198a0a940984084a7a3758493a073807375a1a4715371437175317031) = box27686_27_gram1934_run0 :=
  box27686_27_gram1934_run0_eq

def box27686_27_gram1934 : Tree 12 := .close 19 0x40a990a3a983a073a34198a0a940984084a7a3758493a073807375a1a4715371437175317031
private theorem box27686_27_gram1934_checked : box27686_27_gram1934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1933_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1934_run (by decide +kernel)

private def box27686_27_gram1935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1933_right.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a9409840974084a787a3a0738073a3414031a4714371))).map Grid.toRows)
private def box27686_27_gram1935_run0 : Option (Grid 12) := box27686_27_gram1935_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1935_run0_eq : (box27686_27_gram1933_right.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a9409840974084a787a3a0738073a3414031a4714371)) = box27686_27_gram1935_run0 := by decide +kernel

private theorem box27686_27_gram1935_run : box27686_27_gram1933_right.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a9409840974084a787a3a0738073a3414031a4714371) = box27686_27_gram1935_run0 :=
  box27686_27_gram1935_run0_eq

def box27686_27_gram1935 : Tree 12 := .close 15 0x93a898a3a9839873a9409840974084a787a3a0738073a3414031a4714371
private theorem box27686_27_gram1935_checked : box27686_27_gram1935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1933_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1935_run (by decide +kernel)

def box27686_27_gram1933 : Tree 12 := .split 5 0x87a3a34175a1a471a051 1 7 (-106535309679835) box27686_27_gram1934 box27686_27_gram1935
private theorem box27686_27_gram1933_checked : box27686_27_gram1933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1931_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1933_run box27686_27_gram1933_left_eq box27686_27_gram1933_right_eq box27686_27_gram1934_checked box27686_27_gram1935_checked

def box27686_27_gram1931 : Tree 12 := .split 4 0x4031507343717031 1 10 (129890654105473) box27686_27_gram1932 box27686_27_gram1933
private theorem box27686_27_gram1931_checked : box27686_27_gram1931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1930_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1931_run box27686_27_gram1931_left_eq box27686_27_gram1931_right_eq box27686_27_gram1932_checked box27686_27_gram1933_checked

private def box27686_27_gram1936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1930_right.bind (run row27686Orientation.signs 4 0x5073437175317031))).map Grid.toRows)
private def box27686_27_gram1936_run0 : Option (Grid 12) := box27686_27_gram1936_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1936_run0_eq : (box27686_27_gram1930_right.bind (run row27686Orientation.signs 4 0x5073437175317031)) = box27686_27_gram1936_run0 := by decide +kernel

private theorem box27686_27_gram1936_run : box27686_27_gram1930_right.bind (run row27686Orientation.signs 4 0x5073437175317031) = box27686_27_gram1936_run0 :=
  box27686_27_gram1936_run0_eq

private def box27686_27_gram1936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1936_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram1936_left : Option (Grid 12) := box27686_27_gram1936_leftRows.map Grid.ofRows
private theorem box27686_27_gram1936_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1936_run0 0 0 1 10 (129890654105473) false = box27686_27_gram1936_left := by decide +kernel

private def box27686_27_gram1936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1936_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram1936_right : Option (Grid 12) := box27686_27_gram1936_rightRows.map Grid.ofRows
private theorem box27686_27_gram1936_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1936_run0 0 0 1 10 (129890654105473) true = box27686_27_gram1936_right := by decide +kernel

private def box27686_27_gram1937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1936_left.bind (run row27686Orientation.signs 32 0x917397a1a98090a891749783807387a1819391739174978387a0807387a0807398a087a0a983807387a08073a940984084a787a38493a0738073a3414031435154a1a471a051))).map Grid.toRows)
private def box27686_27_gram1937_run0 : Option (Grid 12) := box27686_27_gram1937_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1937_run0_eq : (box27686_27_gram1936_left.bind (run row27686Orientation.signs 32 0x917397a1a98090a891749783807387a1819391739174978387a0807387a0807398a087a0a983807387a08073a940984084a787a38493a0738073a3414031435154a1a471a051)) = box27686_27_gram1937_run0 := by decide +kernel

private def box27686_27_gram1937_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1937_run0.bind (run row27686Orientation.signs 3 0x917397a1a980))).map Grid.toRows)
private def box27686_27_gram1937_run32 : Option (Grid 12) := box27686_27_gram1937_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1937_run32_eq : (box27686_27_gram1937_run0.bind (run row27686Orientation.signs 3 0x917397a1a980)) = box27686_27_gram1937_run32 := by decide +kernel

private theorem box27686_27_gram1937_run : box27686_27_gram1936_left.bind (run row27686Orientation.signs 35 0x917397a1a98090a891749783807387a1819391739174978387a0807387a0807398a087a0a983807387a08073a940984084a787a38493a0738073a3414031435154a1a471a051) = box27686_27_gram1937_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x917397a1a98090a891749783807387a1819391739174978387a0807387a0807398a087a0a983807387a08073a940984084a787a38493a0738073a3414031435154a1a471a051 box27686_27_gram1937_run0_eq (box27686_27_gram1937_run32_eq)

def box27686_27_gram1937 : Tree 12 := .close 35 0x917397a1a98090a891749783807387a1819391739174978387a0807387a0807398a087a0a983807387a08073a940984084a787a38493a0738073a3414031435154a1a471a051
private theorem box27686_27_gram1937_checked : box27686_27_gram1937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1936_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1937_run (by decide +kernel)

private def box27686_27_gram1938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1936_right.bind (run row27686Orientation.signs 27 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a3a073a341a3755371435175a154a1a471a051))).map Grid.toRows)
private def box27686_27_gram1938_run0 : Option (Grid 12) := box27686_27_gram1938_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1938_run0_eq : (box27686_27_gram1936_right.bind (run row27686Orientation.signs 27 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a3a073a341a3755371435175a154a1a471a051)) = box27686_27_gram1938_run0 := by decide +kernel

private theorem box27686_27_gram1938_run : box27686_27_gram1936_right.bind (run row27686Orientation.signs 27 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a3a073a341a3755371435175a154a1a471a051) = box27686_27_gram1938_run0 :=
  box27686_27_gram1938_run0_eq

private def box27686_27_gram1938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1938_run0 0 0 1 7 (-106535309679835) false).map Grid.toRows)
private def box27686_27_gram1938_left : Option (Grid 12) := box27686_27_gram1938_leftRows.map Grid.ofRows
private theorem box27686_27_gram1938_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1938_run0 0 0 1 7 (-106535309679835) false = box27686_27_gram1938_left := by decide +kernel

private def box27686_27_gram1938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1938_run0 0 0 1 7 (-106535309679835) true).map Grid.toRows)
private def box27686_27_gram1938_right : Option (Grid 12) := box27686_27_gram1938_rightRows.map Grid.ofRows
private theorem box27686_27_gram1938_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1938_run0 0 0 1 7 (-106535309679835) true = box27686_27_gram1938_right := by decide +kernel

private def box27686_27_gram1939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1938_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_27_gram1939_run0 : Option (Grid 12) := box27686_27_gram1939_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1939_run0_eq : (box27686_27_gram1938_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_27_gram1939_run0 := by decide +kernel

private theorem box27686_27_gram1939_run : box27686_27_gram1938_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_27_gram1939_run0 :=
  box27686_27_gram1939_run0_eq

def box27686_27_gram1939 : Tree 12 := .close 2 0xa1757531
private theorem box27686_27_gram1939_checked : box27686_27_gram1939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1938_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1939_run (by decide +kernel)

private def box27686_27_gram1940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1938_right.bind (run row27686Orientation.signs 32 0x93a898a3a983a341a490a980a940984080a4a08490a38493a98380734351a341403187a084a0a9408493807354714351403198a087a0a940a073807375a154a1a4714371703187a0))).map Grid.toRows)
private def box27686_27_gram1940_run0 : Option (Grid 12) := box27686_27_gram1940_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1940_run0_eq : (box27686_27_gram1938_right.bind (run row27686Orientation.signs 32 0x93a898a3a983a341a490a980a940984080a4a08490a38493a98380734351a341403187a084a0a9408493807354714351403198a087a0a940a073807375a154a1a4714371703187a0)) = box27686_27_gram1940_run0 := by decide +kernel

private def box27686_27_gram1940_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1940_run0.bind (run row27686Orientation.signs 4 0x93a898a3a983a341))).map Grid.toRows)
private def box27686_27_gram1940_run32 : Option (Grid 12) := box27686_27_gram1940_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1940_run32_eq : (box27686_27_gram1940_run0.bind (run row27686Orientation.signs 4 0x93a898a3a983a341)) = box27686_27_gram1940_run32 := by decide +kernel

private theorem box27686_27_gram1940_run : box27686_27_gram1938_right.bind (run row27686Orientation.signs 36 0x93a898a3a983a341a490a980a940984080a4a08490a38493a98380734351a341403187a084a0a9408493807354714351403198a087a0a940a073807375a154a1a4714371703187a0) = box27686_27_gram1940_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x93a898a3a983a341a490a980a940984080a4a08490a38493a98380734351a341403187a084a0a9408493807354714351403198a087a0a940a073807375a154a1a4714371703187a0 box27686_27_gram1940_run0_eq (box27686_27_gram1940_run32_eq)

def box27686_27_gram1940 : Tree 12 := .close 36 0x93a898a3a983a341a490a980a940984080a4a08490a38493a98380734351a341403187a084a0a9408493807354714351403198a087a0a940a073807375a154a1a4714371703187a0
private theorem box27686_27_gram1940_checked : box27686_27_gram1940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1938_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1940_run (by decide +kernel)

def box27686_27_gram1938 : Tree 12 := .split 27 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a3a073a341a3755371435175a154a1a471a051 1 7 (-106535309679835) box27686_27_gram1939 box27686_27_gram1940
private theorem box27686_27_gram1938_checked : box27686_27_gram1938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1936_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1938_run box27686_27_gram1938_left_eq box27686_27_gram1938_right_eq box27686_27_gram1939_checked box27686_27_gram1940_checked

def box27686_27_gram1936 : Tree 12 := .split 4 0x5073437175317031 1 10 (129890654105473) box27686_27_gram1937 box27686_27_gram1938
private theorem box27686_27_gram1936_checked : box27686_27_gram1936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1930_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1936_run box27686_27_gram1936_left_eq box27686_27_gram1936_right_eq box27686_27_gram1937_checked box27686_27_gram1938_checked

def box27686_27_gram1930 : Tree 12 := .split 4 0xa9419741917375a1 3 7 (55861298599161) box27686_27_gram1931 box27686_27_gram1936
theorem box27686_27_gram1930_checked : box27686_27_gram1930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1929_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1930_run box27686_27_gram1930_left_eq box27686_27_gram1930_right_eq box27686_27_gram1931_checked box27686_27_gram1936_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
