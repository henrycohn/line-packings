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
private def box27686_27_gram1865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1864_left.bind (run row27686Orientation.signs 4 0x4031327092404371))).map Grid.toRows)
private def box27686_27_gram1865_run0 : Option (Grid 12) := box27686_27_gram1865_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1865_run0_eq : (box27686_27_gram1864_left.bind (run row27686Orientation.signs 4 0x4031327092404371)) = box27686_27_gram1865_run0 := by decide +kernel

private theorem box27686_27_gram1865_run : box27686_27_gram1864_left.bind (run row27686Orientation.signs 4 0x4031327092404371) = box27686_27_gram1865_run0 :=
  box27686_27_gram1865_run0_eq

private def box27686_27_gram1865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1865_run0 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram1865_left : Option (Grid 12) := box27686_27_gram1865_leftRows.map Grid.ofRows
private theorem box27686_27_gram1865_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1865_run0 0 0 1 10 (152481891742644) false = box27686_27_gram1865_left := by decide +kernel

private def box27686_27_gram1865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1865_run0 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram1865_right : Option (Grid 12) := box27686_27_gram1865_rightRows.map Grid.ofRows
private theorem box27686_27_gram1865_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1865_run0 0 0 1 10 (152481891742644) true = box27686_27_gram1865_right := by decide +kernel

private def box27686_27_gram1866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1865_left.bind (run row27686Orientation.signs 10 0x9840849398408493807384a787a3a341a471a051))).map Grid.toRows)
private def box27686_27_gram1866_run0 : Option (Grid 12) := box27686_27_gram1866_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1866_run0_eq : (box27686_27_gram1865_left.bind (run row27686Orientation.signs 10 0x9840849398408493807384a787a3a341a471a051)) = box27686_27_gram1866_run0 := by decide +kernel

private theorem box27686_27_gram1866_run : box27686_27_gram1865_left.bind (run row27686Orientation.signs 10 0x9840849398408493807384a787a3a341a471a051) = box27686_27_gram1866_run0 :=
  box27686_27_gram1866_run0_eq

private def box27686_27_gram1866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1866_run0 0 0 1 7 (-106535309679835) false).map Grid.toRows)
private def box27686_27_gram1866_left : Option (Grid 12) := box27686_27_gram1866_leftRows.map Grid.ofRows
private theorem box27686_27_gram1866_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1866_run0 0 0 1 7 (-106535309679835) false = box27686_27_gram1866_left := by decide +kernel

private def box27686_27_gram1866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1866_run0 0 0 1 7 (-106535309679835) true).map Grid.toRows)
private def box27686_27_gram1866_right : Option (Grid 12) := box27686_27_gram1866_rightRows.map Grid.ofRows
private theorem box27686_27_gram1866_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1866_run0 0 0 1 7 (-106535309679835) true = box27686_27_gram1866_right := by decide +kernel

private def box27686_27_gram1867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1866_left.bind (run row27686Orientation.signs 32 0x70527532325132a052b6b265b573b273a2735273b78132a0b3a9b1989174b7a397a3b79387938193ba83a983b1839873a27391732173a073a34132a0a490a9409740b3a9b398917497a387a390a3a9839873a3415031a490a94087a390a3a9839873a0735371a34140313270a9409840974084a78493a073807375a1a47143717031))).map Grid.toRows)
private def box27686_27_gram1867_run0 : Option (Grid 12) := box27686_27_gram1867_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1867_run0_eq : (box27686_27_gram1866_left.bind (run row27686Orientation.signs 32 0x70527532325132a052b6b265b573b273a2735273b78132a0b3a9b1989174b7a397a3b79387938193ba83a983b1839873a27391732173a073a34132a0a490a9409740b3a9b398917497a387a390a3a9839873a3415031a490a94087a390a3a9839873a0735371a34140313270a9409840974084a78493a073807375a1a47143717031)) = box27686_27_gram1867_run0 := by decide +kernel

private def box27686_27_gram1867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1867_run0.bind (run row27686Orientation.signs 32 0x70527532325132a052b6b265b573b273a2735273b78132a0b3a9b1989174b7a397a3b79387938193ba83a983b1839873a27391732173a073a34132a0a490a9409740))).map Grid.toRows)
private def box27686_27_gram1867_run32 : Option (Grid 12) := box27686_27_gram1867_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1867_run32_eq : (box27686_27_gram1867_run0.bind (run row27686Orientation.signs 32 0x70527532325132a052b6b265b573b273a2735273b78132a0b3a9b1989174b7a397a3b79387938193ba83a983b1839873a27391732173a073a34132a0a490a9409740)) = box27686_27_gram1867_run32 := by decide +kernel

private def box27686_27_gram1867_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1867_run32.bind (run row27686Orientation.signs 1 0x7052))).map Grid.toRows)
private def box27686_27_gram1867_run64 : Option (Grid 12) := box27686_27_gram1867_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1867_run64_eq : (box27686_27_gram1867_run32.bind (run row27686Orientation.signs 1 0x7052)) = box27686_27_gram1867_run64 := by decide +kernel

private theorem box27686_27_gram1867_run : box27686_27_gram1866_left.bind (run row27686Orientation.signs 65 0x70527532325132a052b6b265b573b273a2735273b78132a0b3a9b1989174b7a397a3b79387938193ba83a983b1839873a27391732173a073a34132a0a490a9409740b3a9b398917497a387a390a3a9839873a3415031a490a94087a390a3a9839873a0735371a34140313270a9409840974084a78493a073807375a1a47143717031) = box27686_27_gram1867_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x70527532325132a052b6b265b573b273a2735273b78132a0b3a9b1989174b7a397a3b79387938193ba83a983b1839873a27391732173a073a34132a0a490a9409740b3a9b398917497a387a390a3a9839873a3415031a490a94087a390a3a9839873a0735371a34140313270a9409840974084a78493a073807375a1a47143717031 box27686_27_gram1867_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x70527532325132a052b6b265b573b273a2735273b78132a0b3a9b1989174b7a397a3b79387938193ba83a983b1839873a27391732173a073a34132a0a490a9409740 box27686_27_gram1867_run32_eq (box27686_27_gram1867_run64_eq))

def box27686_27_gram1867 : Tree 12 := .close 65 0x70527532325132a052b6b265b573b273a2735273b78132a0b3a9b1989174b7a397a3b79387938193ba83a983b1839873a27391732173a073a34132a0a490a9409740b3a9b398917497a387a390a3a9839873a3415031a490a94087a390a3a9839873a0735371a34140313270a9409840974084a78493a073807375a1a47143717031
private theorem box27686_27_gram1867_checked : box27686_27_gram1867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1866_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1867_run (by decide +kernel)

private def box27686_27_gram1868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1866_right.bind (run row27686Orientation.signs 5 0x5371984075a1a4718471))).map Grid.toRows)
private def box27686_27_gram1868_run0 : Option (Grid 12) := box27686_27_gram1868_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1868_run0_eq : (box27686_27_gram1866_right.bind (run row27686Orientation.signs 5 0x5371984075a1a4718471)) = box27686_27_gram1868_run0 := by decide +kernel

private theorem box27686_27_gram1868_run : box27686_27_gram1866_right.bind (run row27686Orientation.signs 5 0x5371984075a1a4718471) = box27686_27_gram1868_run0 :=
  box27686_27_gram1868_run0_eq

private def box27686_27_gram1868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1868_run0 0 0 3 7 (26419243361390) false).map Grid.toRows)
private def box27686_27_gram1868_left : Option (Grid 12) := box27686_27_gram1868_leftRows.map Grid.ofRows
private theorem box27686_27_gram1868_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1868_run0 0 0 3 7 (26419243361390) false = box27686_27_gram1868_left := by decide +kernel

private def box27686_27_gram1868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1868_run0 0 0 3 7 (26419243361390) true).map Grid.toRows)
private def box27686_27_gram1868_right : Option (Grid 12) := box27686_27_gram1868_rightRows.map Grid.ofRows
private theorem box27686_27_gram1868_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1868_run0 0 0 3 7 (26419243361390) true = box27686_27_gram1868_right := by decide +kernel

private def box27686_27_gram1869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1868_left.bind (run row27686Orientation.signs 14 0xb783b3988793987397409073974087a32173a3414031327043717031))).map Grid.toRows)
private def box27686_27_gram1869_run0 : Option (Grid 12) := box27686_27_gram1869_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1869_run0_eq : (box27686_27_gram1868_left.bind (run row27686Orientation.signs 14 0xb783b3988793987397409073974087a32173a3414031327043717031)) = box27686_27_gram1869_run0 := by decide +kernel

private theorem box27686_27_gram1869_run : box27686_27_gram1868_left.bind (run row27686Orientation.signs 14 0xb783b3988793987397409073974087a32173a3414031327043717031) = box27686_27_gram1869_run0 :=
  box27686_27_gram1869_run0_eq

private def box27686_27_gram1869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1869_run0 0 0 1 10 (146834082333351) false).map Grid.toRows)
private def box27686_27_gram1869_left : Option (Grid 12) := box27686_27_gram1869_leftRows.map Grid.ofRows
private theorem box27686_27_gram1869_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1869_run0 0 0 1 10 (146834082333351) false = box27686_27_gram1869_left := by decide +kernel

private def box27686_27_gram1869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1869_run0 0 0 1 10 (146834082333351) true).map Grid.toRows)
private def box27686_27_gram1869_right : Option (Grid 12) := box27686_27_gram1869_rightRows.map Grid.ofRows
private theorem box27686_27_gram1869_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1869_run0 0 0 1 10 (146834082333351) true = box27686_27_gram1869_right := by decide +kernel

private def box27686_27_gram1870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1869_left.bind (run row27686Orientation.signs 30 0x21b6b1a561a5b2a3b573ba81a62132a0b398b198b794917498a397a3b193a9839873917381736152a341a94087a3a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_27_gram1870_run0 : Option (Grid 12) := box27686_27_gram1870_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1870_run0_eq : (box27686_27_gram1869_left.bind (run row27686Orientation.signs 30 0x21b6b1a561a5b2a3b573ba81a62132a0b398b198b794917498a397a3b193a9839873917381736152a341a94087a3a2735273a07375a1a471a051a341)) = box27686_27_gram1870_run0 := by decide +kernel

private theorem box27686_27_gram1870_run : box27686_27_gram1869_left.bind (run row27686Orientation.signs 30 0x21b6b1a561a5b2a3b573ba81a62132a0b398b198b794917498a397a3b193a9839873917381736152a341a94087a3a2735273a07375a1a471a051a341) = box27686_27_gram1870_run0 :=
  box27686_27_gram1870_run0_eq

def box27686_27_gram1870 : Tree 12 := .close 30 0x21b6b1a561a5b2a3b573ba81a62132a0b398b198b794917498a397a3b193a9839873917381736152a341a94087a3a2735273a07375a1a471a051a341
private theorem box27686_27_gram1870_checked : box27686_27_gram1870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1869_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1870_run (by decide +kernel)

private def box27686_27_gram1871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1869_right.bind (run row27686Orientation.signs 30 0x52b6b2a3b573b792ba3292a0b3a9b398b26592a39873b573a2735273a940b398b79497a387a390a3a9839873a073a341a94087a375a1a471a051a341))).map Grid.toRows)
private def box27686_27_gram1871_run0 : Option (Grid 12) := box27686_27_gram1871_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1871_run0_eq : (box27686_27_gram1869_right.bind (run row27686Orientation.signs 30 0x52b6b2a3b573b792ba3292a0b3a9b398b26592a39873b573a2735273a940b398b79497a387a390a3a9839873a073a341a94087a375a1a471a051a341)) = box27686_27_gram1871_run0 := by decide +kernel

private theorem box27686_27_gram1871_run : box27686_27_gram1869_right.bind (run row27686Orientation.signs 30 0x52b6b2a3b573b792ba3292a0b3a9b398b26592a39873b573a2735273a940b398b79497a387a390a3a9839873a073a341a94087a375a1a471a051a341) = box27686_27_gram1871_run0 :=
  box27686_27_gram1871_run0_eq

def box27686_27_gram1871 : Tree 12 := .close 30 0x52b6b2a3b573b792ba3292a0b3a9b398b26592a39873b573a2735273a940b398b79497a387a390a3a9839873a073a341a94087a375a1a471a051a341
private theorem box27686_27_gram1871_checked : box27686_27_gram1871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1869_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1871_run (by decide +kernel)

def box27686_27_gram1869 : Tree 12 := .split 14 0xb783b3988793987397409073974087a32173a3414031327043717031 1 10 (146834082333351) box27686_27_gram1870 box27686_27_gram1871
private theorem box27686_27_gram1869_checked : box27686_27_gram1869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1868_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1869_run box27686_27_gram1869_left_eq box27686_27_gram1869_right_eq box27686_27_gram1870_checked box27686_27_gram1871_checked

private def box27686_27_gram1872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1868_right.bind (run row27686Orientation.signs 14 0x87939873a940974087a390a3a983a34140313270a940a07343717031))).map Grid.toRows)
private def box27686_27_gram1872_run0 : Option (Grid 12) := box27686_27_gram1872_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1872_run0_eq : (box27686_27_gram1868_right.bind (run row27686Orientation.signs 14 0x87939873a940974087a390a3a983a34140313270a940a07343717031)) = box27686_27_gram1872_run0 := by decide +kernel

private theorem box27686_27_gram1872_run : box27686_27_gram1868_right.bind (run row27686Orientation.signs 14 0x87939873a940974087a390a3a983a34140313270a940a07343717031) = box27686_27_gram1872_run0 :=
  box27686_27_gram1872_run0_eq

private def box27686_27_gram1872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1872_run0 0 0 1 10 (146834082333351) false).map Grid.toRows)
private def box27686_27_gram1872_left : Option (Grid 12) := box27686_27_gram1872_leftRows.map Grid.ofRows
private theorem box27686_27_gram1872_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1872_run0 0 0 1 10 (146834082333351) false = box27686_27_gram1872_left := by decide +kernel

private def box27686_27_gram1872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1872_run0 0 0 1 10 (146834082333351) true).map Grid.toRows)
private def box27686_27_gram1872_right : Option (Grid 12) := box27686_27_gram1872_rightRows.map Grid.ofRows
private theorem box27686_27_gram1872_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1872_run0 0 0 1 10 (146834082333351) true = box27686_27_gram1872_right := by decide +kernel

private def box27686_27_gram1873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1872_left.bind (run row27686Orientation.signs 23 0x85b995b8b598957498a397a395a385a3a983857354a185715371a341a94087a390a3a983a07375a1a471a051a341))).map Grid.toRows)
private def box27686_27_gram1873_run0 : Option (Grid 12) := box27686_27_gram1873_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1873_run0_eq : (box27686_27_gram1872_left.bind (run row27686Orientation.signs 23 0x85b995b8b598957498a397a395a385a3a983857354a185715371a341a94087a390a3a983a07375a1a471a051a341)) = box27686_27_gram1873_run0 := by decide +kernel

private theorem box27686_27_gram1873_run : box27686_27_gram1872_left.bind (run row27686Orientation.signs 23 0x85b995b8b598957498a397a395a385a3a983857354a185715371a341a94087a390a3a983a07375a1a471a051a341) = box27686_27_gram1873_run0 :=
  box27686_27_gram1873_run0_eq

def box27686_27_gram1873 : Tree 12 := .close 23 0x85b995b8b598957498a397a395a385a3a983857354a185715371a341a94087a390a3a983a07375a1a471a051a341
private theorem box27686_27_gram1873_checked : box27686_27_gram1873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1872_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1873_run (by decide +kernel)

private def box27686_27_gram1874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1872_right.bind (run row27686Orientation.signs 27 0x52b6b2a3b573a273527332a0b3a9b398a983a273b7925371a34192a032a0a940b79497a392a390a3a983a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_27_gram1874_run0 : Option (Grid 12) := box27686_27_gram1874_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1874_run0_eq : (box27686_27_gram1872_right.bind (run row27686Orientation.signs 27 0x52b6b2a3b573a273527332a0b3a9b398a983a273b7925371a34192a032a0a940b79497a392a390a3a983a273a07375a1a471a051a341)) = box27686_27_gram1874_run0 := by decide +kernel

private theorem box27686_27_gram1874_run : box27686_27_gram1872_right.bind (run row27686Orientation.signs 27 0x52b6b2a3b573a273527332a0b3a9b398a983a273b7925371a34192a032a0a940b79497a392a390a3a983a273a07375a1a471a051a341) = box27686_27_gram1874_run0 :=
  box27686_27_gram1874_run0_eq

def box27686_27_gram1874 : Tree 12 := .close 27 0x52b6b2a3b573a273527332a0b3a9b398a983a273b7925371a34192a032a0a940b79497a392a390a3a983a273a07375a1a471a051a341
private theorem box27686_27_gram1874_checked : box27686_27_gram1874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1872_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1874_run (by decide +kernel)

def box27686_27_gram1872 : Tree 12 := .split 14 0x87939873a940974087a390a3a983a34140313270a940a07343717031 1 10 (146834082333351) box27686_27_gram1873 box27686_27_gram1874
private theorem box27686_27_gram1872_checked : box27686_27_gram1872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1868_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1872_run box27686_27_gram1872_left_eq box27686_27_gram1872_right_eq box27686_27_gram1873_checked box27686_27_gram1874_checked

def box27686_27_gram1868 : Tree 12 := .split 5 0x5371984075a1a4718471 3 7 (26419243361390) box27686_27_gram1869 box27686_27_gram1872
private theorem box27686_27_gram1868_checked : box27686_27_gram1868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1866_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1868_run box27686_27_gram1868_left_eq box27686_27_gram1868_right_eq box27686_27_gram1869_checked box27686_27_gram1872_checked

def box27686_27_gram1866 : Tree 12 := .split 10 0x9840849398408493807384a787a3a341a471a051 1 7 (-106535309679835) box27686_27_gram1867 box27686_27_gram1868
private theorem box27686_27_gram1866_checked : box27686_27_gram1866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1865_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1866_run box27686_27_gram1866_left_eq box27686_27_gram1866_right_eq box27686_27_gram1867_checked box27686_27_gram1868_checked

private def box27686_27_gram1875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1865_right.bind (run row27686Orientation.signs 5 0x84a787a382a1a051a341))).map Grid.toRows)
private def box27686_27_gram1875_run0 : Option (Grid 12) := box27686_27_gram1875_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1875_run0_eq : (box27686_27_gram1865_right.bind (run row27686Orientation.signs 5 0x84a787a382a1a051a341)) = box27686_27_gram1875_run0 := by decide +kernel

private theorem box27686_27_gram1875_run : box27686_27_gram1865_right.bind (run row27686Orientation.signs 5 0x84a787a382a1a051a341) = box27686_27_gram1875_run0 :=
  box27686_27_gram1875_run0_eq

private def box27686_27_gram1875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1875_run0 0 0 1 7 (-106535309679835) false).map Grid.toRows)
private def box27686_27_gram1875_left : Option (Grid 12) := box27686_27_gram1875_leftRows.map Grid.ofRows
private theorem box27686_27_gram1875_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1875_run0 0 0 1 7 (-106535309679835) false = box27686_27_gram1875_left := by decide +kernel

private def box27686_27_gram1875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1875_run0 0 0 1 7 (-106535309679835) true).map Grid.toRows)
private def box27686_27_gram1875_right : Option (Grid 12) := box27686_27_gram1875_rightRows.map Grid.ofRows
private theorem box27686_27_gram1875_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1875_run0 0 0 1 7 (-106535309679835) true = box27686_27_gram1875_right := by decide +kernel

private def box27686_27_gram1876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1875_left.bind (run row27686Orientation.signs 32 0xa27332a0ba83a27332a0b39887939873a273537132a09740a273907332a0974061a5a67587a375a390a3a983a273a0735371a341403132a0a9409840a273807375a1a471847143717031))).map Grid.toRows)
private def box27686_27_gram1876_run0 : Option (Grid 12) := box27686_27_gram1876_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1876_run0_eq : (box27686_27_gram1875_left.bind (run row27686Orientation.signs 32 0xa27332a0ba83a27332a0b39887939873a273537132a09740a273907332a0974061a5a67587a375a390a3a983a273a0735371a341403132a0a9409840a273807375a1a471847143717031)) = box27686_27_gram1876_run0 := by decide +kernel

private def box27686_27_gram1876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1876_run0.bind (run row27686Orientation.signs 5 0xa27332a0ba83a27332a0))).map Grid.toRows)
private def box27686_27_gram1876_run32 : Option (Grid 12) := box27686_27_gram1876_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1876_run32_eq : (box27686_27_gram1876_run0.bind (run row27686Orientation.signs 5 0xa27332a0ba83a27332a0)) = box27686_27_gram1876_run32 := by decide +kernel

private theorem box27686_27_gram1876_run : box27686_27_gram1875_left.bind (run row27686Orientation.signs 37 0xa27332a0ba83a27332a0b39887939873a273537132a09740a273907332a0974061a5a67587a375a390a3a983a273a0735371a341403132a0a9409840a273807375a1a471847143717031) = box27686_27_gram1876_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa27332a0ba83a27332a0b39887939873a273537132a09740a273907332a0974061a5a67587a375a390a3a983a273a0735371a341403132a0a9409840a273807375a1a471847143717031 box27686_27_gram1876_run0_eq (box27686_27_gram1876_run32_eq)

private def box27686_27_gram1876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1876_run32 0 0 3 7 (26419243361390) false).map Grid.toRows)
private def box27686_27_gram1876_left : Option (Grid 12) := box27686_27_gram1876_leftRows.map Grid.ofRows
private theorem box27686_27_gram1876_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1876_run32 0 0 3 7 (26419243361390) false = box27686_27_gram1876_left := by decide +kernel

private def box27686_27_gram1876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1876_run32 0 0 3 7 (26419243361390) true).map Grid.toRows)
private def box27686_27_gram1876_right : Option (Grid 12) := box27686_27_gram1876_rightRows.map Grid.ofRows
private theorem box27686_27_gram1876_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1876_run32 0 0 3 7 (26419243361390) true = box27686_27_gram1876_right := by decide +kernel

private def box27686_27_gram1877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1876_left.bind (run row27686Orientation.signs 32 0xb57475b3b793b493b753b562b3a9a9b8b2a852b6b375b265b573a27382735273b732ba81827132a0a9409740b7a8b398b198b1a5b375b26587938193ba83b7839873b573a273527391739073b79292a032a0a94097409140b7a8b398b26592a38793ba839873b573a273527390735471403132a0a9409740b7a8b39887a375a3b7839873a273a07390734371703132a0))).map Grid.toRows)
private def box27686_27_gram1877_run0 : Option (Grid 12) := box27686_27_gram1877_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1877_run0_eq : (box27686_27_gram1876_left.bind (run row27686Orientation.signs 32 0xb57475b3b793b493b753b562b3a9a9b8b2a852b6b375b265b573a27382735273b732ba81827132a0a9409740b7a8b398b198b1a5b375b26587938193ba83b7839873b573a273527391739073b79292a032a0a94097409140b7a8b398b26592a38793ba839873b573a273527390735471403132a0a9409740b7a8b39887a375a3b7839873a273a07390734371703132a0)) = box27686_27_gram1877_run0 := by decide +kernel

private def box27686_27_gram1877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1877_run0.bind (run row27686Orientation.signs 32 0xb57475b3b793b493b753b562b3a9a9b8b2a852b6b375b265b573a27382735273b732ba81827132a0a9409740b7a8b398b198b1a5b375b26587938193ba83b7839873b573a273527391739073b79292a0))).map Grid.toRows)
private def box27686_27_gram1877_run32 : Option (Grid 12) := box27686_27_gram1877_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1877_run32_eq : (box27686_27_gram1877_run0.bind (run row27686Orientation.signs 32 0xb57475b3b793b493b753b562b3a9a9b8b2a852b6b375b265b573a27382735273b732ba81827132a0a9409740b7a8b398b198b1a5b375b26587938193ba83b7839873b573a273527391739073b79292a0)) = box27686_27_gram1877_run32 := by decide +kernel

private def box27686_27_gram1877_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1877_run32.bind (run row27686Orientation.signs 8 0xb57475b3b793b493b753b562b3a9a9b8))).map Grid.toRows)
private def box27686_27_gram1877_run64 : Option (Grid 12) := box27686_27_gram1877_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1877_run64_eq : (box27686_27_gram1877_run32.bind (run row27686Orientation.signs 8 0xb57475b3b793b493b753b562b3a9a9b8)) = box27686_27_gram1877_run64 := by decide +kernel

private theorem box27686_27_gram1877_run : box27686_27_gram1876_left.bind (run row27686Orientation.signs 72 0xb57475b3b793b493b753b562b3a9a9b8b2a852b6b375b265b573a27382735273b732ba81827132a0a9409740b7a8b398b198b1a5b375b26587938193ba83b7839873b573a273527391739073b79292a032a0a94097409140b7a8b398b26592a38793ba839873b573a273527390735471403132a0a9409740b7a8b39887a375a3b7839873a273a07390734371703132a0) = box27686_27_gram1877_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0xb57475b3b793b493b753b562b3a9a9b8b2a852b6b375b265b573a27382735273b732ba81827132a0a9409740b7a8b398b198b1a5b375b26587938193ba83b7839873b573a273527391739073b79292a032a0a94097409140b7a8b398b26592a38793ba839873b573a273527390735471403132a0a9409740b7a8b39887a375a3b7839873a273a07390734371703132a0 box27686_27_gram1877_run0_eq (run_from_eq row27686Orientation.signs 32 8 0xb57475b3b793b493b753b562b3a9a9b8b2a852b6b375b265b573a27382735273b732ba81827132a0a9409740b7a8b398b198b1a5b375b26587938193ba83b7839873b573a273527391739073b79292a0 box27686_27_gram1877_run32_eq (box27686_27_gram1877_run64_eq))

def box27686_27_gram1877 : Tree 12 := .close 72 0xb57475b3b793b493b753b562b3a9a9b8b2a852b6b375b265b573a27382735273b732ba81827132a0a9409740b7a8b398b198b1a5b375b26587938193ba83b7839873b573a273527391739073b79292a032a0a94097409140b7a8b398b26592a38793ba839873b573a273527390735471403132a0a9409740b7a8b39887a375a3b7839873a273a07390734371703132a0
private theorem box27686_27_gram1877_checked : box27686_27_gram1877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1876_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1877_run (by decide +kernel)

private def box27686_27_gram1878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1876_right.bind (run row27686Orientation.signs 32 0xb58686b585b4b493b5738573b3a2ba32b73285715471b2618621b7a8b398b19884a7b1a561a5a675879381939873b573a273827391732173ba92b792a62132a0a94097409140b7a8b3a8b39861a5b26587a375a392a38793ba839873b573a27352732173a3414031a62192a032a0a9409740b7a8b39887a375a3b7839873a2732173a07390735371437132717531703132a0))).map Grid.toRows)
private def box27686_27_gram1878_run0 : Option (Grid 12) := box27686_27_gram1878_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1878_run0_eq : (box27686_27_gram1876_right.bind (run row27686Orientation.signs 32 0xb58686b585b4b493b5738573b3a2ba32b73285715471b2618621b7a8b398b19884a7b1a561a5a675879381939873b573a273827391732173ba92b792a62132a0a94097409140b7a8b3a8b39861a5b26587a375a392a38793ba839873b573a27352732173a3414031a62192a032a0a9409740b7a8b39887a375a3b7839873a2732173a07390735371437132717531703132a0)) = box27686_27_gram1878_run0 := by decide +kernel

private def box27686_27_gram1878_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1878_run0.bind (run row27686Orientation.signs 32 0xb58686b585b4b493b5738573b3a2ba32b73285715471b2618621b7a8b398b19884a7b1a561a5a675879381939873b573a273827391732173ba92b792a62132a0a94097409140b7a8b3a8b39861a5b26587a3))).map Grid.toRows)
private def box27686_27_gram1878_run32 : Option (Grid 12) := box27686_27_gram1878_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1878_run32_eq : (box27686_27_gram1878_run0.bind (run row27686Orientation.signs 32 0xb58686b585b4b493b5738573b3a2ba32b73285715471b2618621b7a8b398b19884a7b1a561a5a675879381939873b573a273827391732173ba92b792a62132a0a94097409140b7a8b3a8b39861a5b26587a3)) = box27686_27_gram1878_run32 := by decide +kernel

private def box27686_27_gram1878_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1878_run32.bind (run row27686Orientation.signs 9 0xb58686b585b4b493b5738573b3a2ba32b732))).map Grid.toRows)
private def box27686_27_gram1878_run64 : Option (Grid 12) := box27686_27_gram1878_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1878_run64_eq : (box27686_27_gram1878_run32.bind (run row27686Orientation.signs 9 0xb58686b585b4b493b5738573b3a2ba32b732)) = box27686_27_gram1878_run64 := by decide +kernel

private theorem box27686_27_gram1878_run : box27686_27_gram1876_right.bind (run row27686Orientation.signs 73 0xb58686b585b4b493b5738573b3a2ba32b73285715471b2618621b7a8b398b19884a7b1a561a5a675879381939873b573a273827391732173ba92b792a62132a0a94097409140b7a8b3a8b39861a5b26587a375a392a38793ba839873b573a27352732173a3414031a62192a032a0a9409740b7a8b39887a375a3b7839873a2732173a07390735371437132717531703132a0) = box27686_27_gram1878_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0xb58686b585b4b493b5738573b3a2ba32b73285715471b2618621b7a8b398b19884a7b1a561a5a675879381939873b573a273827391732173ba92b792a62132a0a94097409140b7a8b3a8b39861a5b26587a375a392a38793ba839873b573a27352732173a3414031a62192a032a0a9409740b7a8b39887a375a3b7839873a2732173a07390735371437132717531703132a0 box27686_27_gram1878_run0_eq (run_from_eq row27686Orientation.signs 32 9 0xb58686b585b4b493b5738573b3a2ba32b73285715471b2618621b7a8b398b19884a7b1a561a5a675879381939873b573a273827391732173ba92b792a62132a0a94097409140b7a8b3a8b39861a5b26587a3 box27686_27_gram1878_run32_eq (box27686_27_gram1878_run64_eq))

def box27686_27_gram1878 : Tree 12 := .close 73 0xb58686b585b4b493b5738573b3a2ba32b73285715471b2618621b7a8b398b19884a7b1a561a5a675879381939873b573a273827391732173ba92b792a62132a0a94097409140b7a8b3a8b39861a5b26587a375a392a38793ba839873b573a27352732173a3414031a62192a032a0a9409740b7a8b39887a375a3b7839873a2732173a07390735371437132717531703132a0
private theorem box27686_27_gram1878_checked : box27686_27_gram1878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1876_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1878_run (by decide +kernel)

def box27686_27_gram1876 : Tree 12 := .split 37 0xa27332a0ba83a27332a0b39887939873a273537132a09740a273907332a0974061a5a67587a375a390a3a983a273a0735371a341403132a0a9409840a273807375a1a471847143717031 3 7 (26419243361390) box27686_27_gram1877 box27686_27_gram1878
private theorem box27686_27_gram1876_checked : box27686_27_gram1876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1875_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1876_run box27686_27_gram1876_left_eq box27686_27_gram1876_right_eq box27686_27_gram1877_checked box27686_27_gram1878_checked

private def box27686_27_gram1879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1875_right.bind (run row27686Orientation.signs 12 0x90a3a940a073a34140319840807375a1a471847143717031))).map Grid.toRows)
private def box27686_27_gram1879_run0 : Option (Grid 12) := box27686_27_gram1879_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1879_run0_eq : (box27686_27_gram1875_right.bind (run row27686Orientation.signs 12 0x90a3a940a073a34140319840807375a1a471847143717031)) = box27686_27_gram1879_run0 := by decide +kernel

private theorem box27686_27_gram1879_run : box27686_27_gram1875_right.bind (run row27686Orientation.signs 12 0x90a3a940a073a34140319840807375a1a471847143717031) = box27686_27_gram1879_run0 :=
  box27686_27_gram1879_run0_eq

private def box27686_27_gram1879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1879_run0 0 0 3 7 (26419243361390) false).map Grid.toRows)
private def box27686_27_gram1879_left : Option (Grid 12) := box27686_27_gram1879_leftRows.map Grid.ofRows
private theorem box27686_27_gram1879_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1879_run0 0 0 3 7 (26419243361390) false = box27686_27_gram1879_left := by decide +kernel

private def box27686_27_gram1879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1879_run0 0 0 3 7 (26419243361390) true).map Grid.toRows)
private def box27686_27_gram1879_right : Option (Grid 12) := box27686_27_gram1879_rightRows.map Grid.ofRows
private theorem box27686_27_gram1879_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1879_run0 0 0 3 7 (26419243361390) true = box27686_27_gram1879_right := by decide +kernel

private def box27686_27_gram1880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1879_left.bind (run row27686Orientation.signs 32 0x21b821a5b175b26581939873b573b792b562753292a0a94097409140b7a8b2a8b39752b6b265b18492a390a3b5735273b792ba81a9409740a9b8b7a8b2a8b398b198b26575a392a390a3879381939873b57352739173ba81b781537192a0a94097409140b7a8b398b19875a390a38793b1938193ba839873a273827391732173537132a0a94097409140b3a8b39887a390a39873a34140313270a940974087a38493a07343717031))).map Grid.toRows)
private def box27686_27_gram1880_run0 : Option (Grid 12) := box27686_27_gram1880_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1880_run0_eq : (box27686_27_gram1879_left.bind (run row27686Orientation.signs 32 0x21b821a5b175b26581939873b573b792b562753292a0a94097409140b7a8b2a8b39752b6b265b18492a390a3b5735273b792ba81a9409740a9b8b7a8b2a8b398b198b26575a392a390a3879381939873b57352739173ba81b781537192a0a94097409140b7a8b398b19875a390a38793b1938193ba839873a273827391732173537132a0a94097409140b3a8b39887a390a39873a34140313270a940974087a38493a07343717031)) = box27686_27_gram1880_run0 := by decide +kernel

private def box27686_27_gram1880_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1880_run0.bind (run row27686Orientation.signs 32 0x21b821a5b175b26581939873b573b792b562753292a0a94097409140b7a8b2a8b39752b6b265b18492a390a3b5735273b792ba81a9409740a9b8b7a8b2a8b398b198b26575a392a390a3879381939873b57352739173ba81b781537192a0a94097409140b7a8b398))).map Grid.toRows)
private def box27686_27_gram1880_run32 : Option (Grid 12) := box27686_27_gram1880_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1880_run32_eq : (box27686_27_gram1880_run0.bind (run row27686Orientation.signs 32 0x21b821a5b175b26581939873b573b792b562753292a0a94097409140b7a8b2a8b39752b6b265b18492a390a3b5735273b792ba81a9409740a9b8b7a8b2a8b398b198b26575a392a390a3879381939873b57352739173ba81b781537192a0a94097409140b7a8b398)) = box27686_27_gram1880_run32 := by decide +kernel

private def box27686_27_gram1880_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1880_run32.bind (run row27686Orientation.signs 20 0x21b821a5b175b26581939873b573b792b562753292a0a94097409140b7a8b2a8b39752b6b265b184))).map Grid.toRows)
private def box27686_27_gram1880_run64 : Option (Grid 12) := box27686_27_gram1880_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1880_run64_eq : (box27686_27_gram1880_run32.bind (run row27686Orientation.signs 20 0x21b821a5b175b26581939873b573b792b562753292a0a94097409140b7a8b2a8b39752b6b265b184)) = box27686_27_gram1880_run64 := by decide +kernel

private theorem box27686_27_gram1880_run : box27686_27_gram1879_left.bind (run row27686Orientation.signs 84 0x21b821a5b175b26581939873b573b792b562753292a0a94097409140b7a8b2a8b39752b6b265b18492a390a3b5735273b792ba81a9409740a9b8b7a8b2a8b398b198b26575a392a390a3879381939873b57352739173ba81b781537192a0a94097409140b7a8b398b19875a390a38793b1938193ba839873a273827391732173537132a0a94097409140b3a8b39887a390a39873a34140313270a940974087a38493a07343717031) = box27686_27_gram1880_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x21b821a5b175b26581939873b573b792b562753292a0a94097409140b7a8b2a8b39752b6b265b18492a390a3b5735273b792ba81a9409740a9b8b7a8b2a8b398b198b26575a392a390a3879381939873b57352739173ba81b781537192a0a94097409140b7a8b398b19875a390a38793b1938193ba839873a273827391732173537132a0a94097409140b3a8b39887a390a39873a34140313270a940974087a38493a07343717031 box27686_27_gram1880_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x21b821a5b175b26581939873b573b792b562753292a0a94097409140b7a8b2a8b39752b6b265b18492a390a3b5735273b792ba81a9409740a9b8b7a8b2a8b398b198b26575a392a390a3879381939873b57352739173ba81b781537192a0a94097409140b7a8b398 box27686_27_gram1880_run32_eq (box27686_27_gram1880_run64_eq))

def box27686_27_gram1880 : Tree 12 := .close 84 0x21b821a5b175b26581939873b573b792b562753292a0a94097409140b7a8b2a8b39752b6b265b18492a390a3b5735273b792ba81a9409740a9b8b7a8b2a8b398b198b26575a392a390a3879381939873b57352739173ba81b781537192a0a94097409140b7a8b398b19875a390a38793b1938193ba839873a273827391732173537132a0a94097409140b3a8b39887a390a39873a34140313270a940974087a38493a07343717031
private theorem box27686_27_gram1880_checked : box27686_27_gram1880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1879_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1880_run (by decide +kernel)

private def box27686_27_gram1881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1879_right.bind (run row27686Orientation.signs 32 0x752121b852b621a5b175b265b573b562b1626152b7327532b2a8b39752b6b265b5735273b792ba819740b7a8b2a8b398b198b26575a392a390a3879381939873b57352739173ba81b781537192a0a94097409140b7a8b398b19875a390a38793b1938193ba8398739173a94097409140b39890a39873a27382732173537132a0a9409740b3a887a375a35371a34140313270a07343717031))).map Grid.toRows)
private def box27686_27_gram1881_run0 : Option (Grid 12) := box27686_27_gram1881_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1881_run0_eq : (box27686_27_gram1879_right.bind (run row27686Orientation.signs 32 0x752121b852b621a5b175b265b573b562b1626152b7327532b2a8b39752b6b265b5735273b792ba819740b7a8b2a8b398b198b26575a392a390a3879381939873b57352739173ba81b781537192a0a94097409140b7a8b398b19875a390a38793b1938193ba8398739173a94097409140b39890a39873a27382732173537132a0a9409740b3a887a375a35371a34140313270a07343717031)) = box27686_27_gram1881_run0 := by decide +kernel

private def box27686_27_gram1881_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1881_run0.bind (run row27686Orientation.signs 32 0x752121b852b621a5b175b265b573b562b1626152b7327532b2a8b39752b6b265b5735273b792ba819740b7a8b2a8b398b198b26575a392a390a3879381939873b57352739173ba81b781537192a0a94097409140b7a8b398))).map Grid.toRows)
private def box27686_27_gram1881_run32 : Option (Grid 12) := box27686_27_gram1881_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1881_run32_eq : (box27686_27_gram1881_run0.bind (run row27686Orientation.signs 32 0x752121b852b621a5b175b265b573b562b1626152b7327532b2a8b39752b6b265b5735273b792ba819740b7a8b2a8b398b198b26575a392a390a3879381939873b57352739173ba81b781537192a0a94097409140b7a8b398)) = box27686_27_gram1881_run32 := by decide +kernel

private def box27686_27_gram1881_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1881_run32.bind (run row27686Orientation.signs 12 0x752121b852b621a5b175b265b573b562b1626152b7327532))).map Grid.toRows)
private def box27686_27_gram1881_run64 : Option (Grid 12) := box27686_27_gram1881_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1881_run64_eq : (box27686_27_gram1881_run32.bind (run row27686Orientation.signs 12 0x752121b852b621a5b175b265b573b562b1626152b7327532)) = box27686_27_gram1881_run64 := by decide +kernel

private theorem box27686_27_gram1881_run : box27686_27_gram1879_right.bind (run row27686Orientation.signs 76 0x752121b852b621a5b175b265b573b562b1626152b7327532b2a8b39752b6b265b5735273b792ba819740b7a8b2a8b398b198b26575a392a390a3879381939873b57352739173ba81b781537192a0a94097409140b7a8b398b19875a390a38793b1938193ba8398739173a94097409140b39890a39873a27382732173537132a0a9409740b3a887a375a35371a34140313270a07343717031) = box27686_27_gram1881_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x752121b852b621a5b175b265b573b562b1626152b7327532b2a8b39752b6b265b5735273b792ba819740b7a8b2a8b398b198b26575a392a390a3879381939873b57352739173ba81b781537192a0a94097409140b7a8b398b19875a390a38793b1938193ba8398739173a94097409140b39890a39873a27382732173537132a0a9409740b3a887a375a35371a34140313270a07343717031 box27686_27_gram1881_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x752121b852b621a5b175b265b573b562b1626152b7327532b2a8b39752b6b265b5735273b792ba819740b7a8b2a8b398b198b26575a392a390a3879381939873b57352739173ba81b781537192a0a94097409140b7a8b398 box27686_27_gram1881_run32_eq (box27686_27_gram1881_run64_eq))

def box27686_27_gram1881 : Tree 12 := .close 76 0x752121b852b621a5b175b265b573b562b1626152b7327532b2a8b39752b6b265b5735273b792ba819740b7a8b2a8b398b198b26575a392a390a3879381939873b57352739173ba81b781537192a0a94097409140b7a8b398b19875a390a38793b1938193ba8398739173a94097409140b39890a39873a27382732173537132a0a9409740b3a887a375a35371a34140313270a07343717031
private theorem box27686_27_gram1881_checked : box27686_27_gram1881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1879_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1881_run (by decide +kernel)

def box27686_27_gram1879 : Tree 12 := .split 12 0x90a3a940a073a34140319840807375a1a471847143717031 3 7 (26419243361390) box27686_27_gram1880 box27686_27_gram1881
private theorem box27686_27_gram1879_checked : box27686_27_gram1879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1875_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1879_run box27686_27_gram1879_left_eq box27686_27_gram1879_right_eq box27686_27_gram1880_checked box27686_27_gram1881_checked

def box27686_27_gram1875 : Tree 12 := .split 5 0x84a787a382a1a051a341 1 7 (-106535309679835) box27686_27_gram1876 box27686_27_gram1879
private theorem box27686_27_gram1875_checked : box27686_27_gram1875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1865_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1875_run box27686_27_gram1875_left_eq box27686_27_gram1875_right_eq box27686_27_gram1876_checked box27686_27_gram1879_checked

def box27686_27_gram1865 : Tree 12 := .split 4 0x4031327092404371 1 10 (152481891742644) box27686_27_gram1866 box27686_27_gram1875
theorem box27686_27_gram1865_checked : box27686_27_gram1865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1864_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1865_run box27686_27_gram1865_left_eq box27686_27_gram1865_right_eq box27686_27_gram1866_checked box27686_27_gram1875_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
