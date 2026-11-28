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
private theorem box27686_27_gram1882_run : box27686_27_gram1864_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1864_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1864_right

private def box27686_27_gram1882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1864_right 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram1882_left : Option (Grid 12) := box27686_27_gram1882_leftRows.map Grid.ofRows
private theorem box27686_27_gram1882_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1864_right 0 0 1 10 (152481891742644) false = box27686_27_gram1882_left := by decide +kernel

private def box27686_27_gram1882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1864_right 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram1882_right : Option (Grid 12) := box27686_27_gram1882_rightRows.map Grid.ofRows
private theorem box27686_27_gram1882_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1864_right 0 0 1 10 (152481891742644) true = box27686_27_gram1882_right := by decide +kernel

private def box27686_27_gram1883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1882_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_27_gram1883_run0 : Option (Grid 12) := box27686_27_gram1883_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1883_run0_eq : (box27686_27_gram1882_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_27_gram1883_run0 := by decide +kernel

private theorem box27686_27_gram1883_run : box27686_27_gram1882_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_27_gram1883_run0 :=
  box27686_27_gram1883_run0_eq

private def box27686_27_gram1883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1883_run0 0 0 1 7 (-106535309679835) false).map Grid.toRows)
private def box27686_27_gram1883_left : Option (Grid 12) := box27686_27_gram1883_leftRows.map Grid.ofRows
private theorem box27686_27_gram1883_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1883_run0 0 0 1 7 (-106535309679835) false = box27686_27_gram1883_left := by decide +kernel

private def box27686_27_gram1883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1883_run0 0 0 1 7 (-106535309679835) true).map Grid.toRows)
private def box27686_27_gram1883_right : Option (Grid 12) := box27686_27_gram1883_rightRows.map Grid.ofRows
private theorem box27686_27_gram1883_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1883_run0 0 0 1 7 (-106535309679835) true = box27686_27_gram1883_right := by decide +kernel

private def box27686_27_gram1884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1883_left.bind (run row27686Orientation.signs 20 0x93a898a3a341a490a94090a3a9839873a9409840974084a787a380a3a073a3414031a47143717031))).map Grid.toRows)
private def box27686_27_gram1884_run0 : Option (Grid 12) := box27686_27_gram1884_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1884_run0_eq : (box27686_27_gram1883_left.bind (run row27686Orientation.signs 20 0x93a898a3a341a490a94090a3a9839873a9409840974084a787a380a3a073a3414031a47143717031)) = box27686_27_gram1884_run0 := by decide +kernel

private theorem box27686_27_gram1884_run : box27686_27_gram1883_left.bind (run row27686Orientation.signs 20 0x93a898a3a341a490a94090a3a9839873a9409840974084a787a380a3a073a3414031a47143717031) = box27686_27_gram1884_run0 :=
  box27686_27_gram1884_run0_eq

def box27686_27_gram1884 : Tree 12 := .close 20 0x93a898a3a341a490a94090a3a9839873a9409840974084a787a380a3a073a3414031a47143717031
private theorem box27686_27_gram1884_checked : box27686_27_gram1884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1883_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1884_run (by decide +kernel)

private def box27686_27_gram1885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1883_right.bind (run row27686Orientation.signs 28 0x90a38793a9409740b398b79497a390a3a9839873a9409840974084a787a390a380a3a9839273a073a34140313270a94075a1a47143717031))).map Grid.toRows)
private def box27686_27_gram1885_run0 : Option (Grid 12) := box27686_27_gram1885_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1885_run0_eq : (box27686_27_gram1883_right.bind (run row27686Orientation.signs 28 0x90a38793a9409740b398b79497a390a3a9839873a9409840974084a787a390a380a3a9839273a073a34140313270a94075a1a47143717031)) = box27686_27_gram1885_run0 := by decide +kernel

private theorem box27686_27_gram1885_run : box27686_27_gram1883_right.bind (run row27686Orientation.signs 28 0x90a38793a9409740b398b79497a390a3a9839873a9409840974084a787a390a380a3a9839273a073a34140313270a94075a1a47143717031) = box27686_27_gram1885_run0 :=
  box27686_27_gram1885_run0_eq

private def box27686_27_gram1885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1885_run0 0 0 3 7 (38196065456498) false).map Grid.toRows)
private def box27686_27_gram1885_left : Option (Grid 12) := box27686_27_gram1885_leftRows.map Grid.ofRows
private theorem box27686_27_gram1885_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1885_run0 0 0 3 7 (38196065456498) false = box27686_27_gram1885_left := by decide +kernel

private def box27686_27_gram1885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1885_run0 0 0 3 7 (38196065456498) true).map Grid.toRows)
private def box27686_27_gram1885_right : Option (Grid 12) := box27686_27_gram1885_rightRows.map Grid.ofRows
private theorem box27686_27_gram1885_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1885_run0 0 0 3 7 (38196065456498) true = box27686_27_gram1885_right := by decide +kernel

private def box27686_27_gram1886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1885_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b7a8b2a852b6b265b2a3b573a27382735273ba81b78132a0b7a8b398b19887a38793b1938193ba8398739173a073a34132709740b3a9b39897a387a3987343717031))).map Grid.toRows)
private def box27686_27_gram1886_run0 : Option (Grid 12) := box27686_27_gram1886_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1886_run0_eq : (box27686_27_gram1885_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b7a8b2a852b6b265b2a3b573a27382735273ba81b78132a0b7a8b398b19887a38793b1938193ba8398739173a073a34132709740b3a9b39897a387a3987343717031)) = box27686_27_gram1886_run0 := by decide +kernel

private def box27686_27_gram1886_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1886_run0.bind (run row27686Orientation.signs 7 0xb265b573b273b753b562b732b7a8))).map Grid.toRows)
private def box27686_27_gram1886_run32 : Option (Grid 12) := box27686_27_gram1886_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1886_run32_eq : (box27686_27_gram1886_run0.bind (run row27686Orientation.signs 7 0xb265b573b273b753b562b732b7a8)) = box27686_27_gram1886_run32 := by decide +kernel

private theorem box27686_27_gram1886_run : box27686_27_gram1885_left.bind (run row27686Orientation.signs 39 0xb265b573b273b753b562b732b7a8b2a852b6b265b2a3b573a27382735273ba81b78132a0b7a8b398b19887a38793b1938193ba8398739173a073a34132709740b3a9b39897a387a3987343717031) = box27686_27_gram1886_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb265b573b273b753b562b732b7a8b2a852b6b265b2a3b573a27382735273ba81b78132a0b7a8b398b19887a38793b1938193ba8398739173a073a34132709740b3a9b39897a387a3987343717031 box27686_27_gram1886_run0_eq (box27686_27_gram1886_run32_eq)

def box27686_27_gram1886 : Tree 12 := .close 39 0xb265b573b273b753b562b732b7a8b2a852b6b265b2a3b573a27382735273ba81b78132a0b7a8b398b19887a38793b1938193ba8398739173a073a34132709740b3a9b39897a387a3987343717031
private theorem box27686_27_gram1886_checked : box27686_27_gram1886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1885_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1886_run (by decide +kernel)

private def box27686_27_gram1887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1885_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b732ba81b781b7a8b398b198b265b2a38793b19381939873b57352739173ba92b79292a032a0a9409740b3a9b7a8b26597a387a392a390a3ba83a983b573a2735273a341403132a03270a940b3a9b398b7839873a073537143717031))).map Grid.toRows)
private def box27686_27_gram1887_run0 : Option (Grid 12) := box27686_27_gram1887_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1887_run0_eq : (box27686_27_gram1885_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b732ba81b781b7a8b398b198b265b2a38793b19381939873b57352739173ba92b79292a032a0a9409740b3a9b7a8b26597a387a392a390a3ba83a983b573a2735273a341403132a03270a940b3a9b398b7839873a073537143717031)) = box27686_27_gram1887_run0 := by decide +kernel

private def box27686_27_gram1887_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1887_run0.bind (run row27686Orientation.signs 17 0x52b6b2a3b573b732ba81b781b7a8b398b198b265b2a38793b19381939873b5735273))).map Grid.toRows)
private def box27686_27_gram1887_run32 : Option (Grid 12) := box27686_27_gram1887_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1887_run32_eq : (box27686_27_gram1887_run0.bind (run row27686Orientation.signs 17 0x52b6b2a3b573b732ba81b781b7a8b398b198b265b2a38793b19381939873b5735273)) = box27686_27_gram1887_run32 := by decide +kernel

private theorem box27686_27_gram1887_run : box27686_27_gram1885_right.bind (run row27686Orientation.signs 49 0x52b6b2a3b573b732ba81b781b7a8b398b198b265b2a38793b19381939873b57352739173ba92b79292a032a0a9409740b3a9b7a8b26597a387a392a390a3ba83a983b573a2735273a341403132a03270a940b3a9b398b7839873a073537143717031) = box27686_27_gram1887_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x52b6b2a3b573b732ba81b781b7a8b398b198b265b2a38793b19381939873b57352739173ba92b79292a032a0a9409740b3a9b7a8b26597a387a392a390a3ba83a983b573a2735273a341403132a03270a940b3a9b398b7839873a073537143717031 box27686_27_gram1887_run0_eq (box27686_27_gram1887_run32_eq)

def box27686_27_gram1887 : Tree 12 := .close 49 0x52b6b2a3b573b732ba81b781b7a8b398b198b265b2a38793b19381939873b57352739173ba92b79292a032a0a9409740b3a9b7a8b26597a387a392a390a3ba83a983b573a2735273a341403132a03270a940b3a9b398b7839873a073537143717031
private theorem box27686_27_gram1887_checked : box27686_27_gram1887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1885_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1887_run (by decide +kernel)

def box27686_27_gram1885 : Tree 12 := .split 28 0x90a38793a9409740b398b79497a390a3a9839873a9409840974084a787a390a380a3a9839273a073a34140313270a94075a1a47143717031 3 7 (38196065456498) box27686_27_gram1886 box27686_27_gram1887
private theorem box27686_27_gram1885_checked : box27686_27_gram1885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1883_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1885_run box27686_27_gram1885_left_eq box27686_27_gram1885_right_eq box27686_27_gram1886_checked box27686_27_gram1887_checked

def box27686_27_gram1883 : Tree 12 := .split 1 0xa051 1 7 (-106535309679835) box27686_27_gram1884 box27686_27_gram1885
private theorem box27686_27_gram1883_checked : box27686_27_gram1883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1882_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1883_run box27686_27_gram1883_left_eq box27686_27_gram1883_right_eq box27686_27_gram1884_checked box27686_27_gram1885_checked

private def box27686_27_gram1888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1882_right.bind (run row27686Orientation.signs 32 0xa27332a0a27332a0a27332a090a3a27332a0a940a273a341403132a043a7a273a34132a0984043a775a38493a983a273a07380735371a3414031327084a743a798a387a375a370a3a471a051a341))).map Grid.toRows)
private def box27686_27_gram1888_run0 : Option (Grid 12) := box27686_27_gram1888_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1888_run0_eq : (box27686_27_gram1882_right.bind (run row27686Orientation.signs 32 0xa27332a0a27332a0a27332a090a3a27332a0a940a273a341403132a043a7a273a34132a0984043a775a38493a983a273a07380735371a3414031327084a743a798a387a375a370a3a471a051a341)) = box27686_27_gram1888_run0 := by decide +kernel

private def box27686_27_gram1888_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1888_run0.bind (run row27686Orientation.signs 7 0xa27332a0a27332a0a27332a090a3))).map Grid.toRows)
private def box27686_27_gram1888_run32 : Option (Grid 12) := box27686_27_gram1888_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1888_run32_eq : (box27686_27_gram1888_run0.bind (run row27686Orientation.signs 7 0xa27332a0a27332a0a27332a090a3)) = box27686_27_gram1888_run32 := by decide +kernel

private theorem box27686_27_gram1888_run : box27686_27_gram1882_right.bind (run row27686Orientation.signs 39 0xa27332a0a27332a0a27332a090a3a27332a0a940a273a341403132a043a7a273a34132a0984043a775a38493a983a273a07380735371a3414031327084a743a798a387a375a370a3a471a051a341) = box27686_27_gram1888_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa27332a0a27332a0a27332a090a3a27332a0a940a273a341403132a043a7a273a34132a0984043a775a38493a983a273a07380735371a3414031327084a743a798a387a375a370a3a471a051a341 box27686_27_gram1888_run0_eq (box27686_27_gram1888_run32_eq)

private def box27686_27_gram1888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1888_run32 0 0 1 7 (-106535309679835) false).map Grid.toRows)
private def box27686_27_gram1888_left : Option (Grid 12) := box27686_27_gram1888_leftRows.map Grid.ofRows
private theorem box27686_27_gram1888_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1888_run32 0 0 1 7 (-106535309679835) false = box27686_27_gram1888_left := by decide +kernel

private def box27686_27_gram1888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1888_run32 0 0 1 7 (-106535309679835) true).map Grid.toRows)
private def box27686_27_gram1888_right : Option (Grid 12) := box27686_27_gram1888_rightRows.map Grid.ofRows
private theorem box27686_27_gram1888_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1888_run32 0 0 1 7 (-106535309679835) true = box27686_27_gram1888_right := by decide +kernel

private def box27686_27_gram1889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1888_left.bind (run row27686Orientation.signs 32 0x9032926132619631632132a0914063a996b898b691a561a5a67575a392a3987396739573a273217353717351a3414031a62186217621632132a0a940974086b996a561a5437587a375a370a3819398739573a2739273827391732173a07390737632547153717351a3414031a62132a0a94097409540914061a5437587a375a390a370a3a2732173a073765354715371a341543150314031a62132a0a94061a5a67575a3a2732173a0736372a47163715371437132717531703132a0))).map Grid.toRows)
private def box27686_27_gram1889_run0 : Option (Grid 12) := box27686_27_gram1889_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1889_run0_eq : (box27686_27_gram1888_left.bind (run row27686Orientation.signs 32 0x9032926132619631632132a0914063a996b898b691a561a5a67575a392a3987396739573a273217353717351a3414031a62186217621632132a0a940974086b996a561a5437587a375a370a3819398739573a2739273827391732173a07390737632547153717351a3414031a62132a0a94097409540914061a5437587a375a390a370a3a2732173a073765354715371a341543150314031a62132a0a94061a5a67575a3a2732173a0736372a47163715371437132717531703132a0)) = box27686_27_gram1889_run0 := by decide +kernel

private def box27686_27_gram1889_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1889_run0.bind (run row27686Orientation.signs 32 0x9032926132619631632132a0914063a996b898b691a561a5a67575a392a3987396739573a273217353717351a3414031a62186217621632132a0a940974086b996a561a5437587a375a370a3819398739573a2739273827391732173a07390737632547153717351a3414031a62132a0a94097409540914061a54375))).map Grid.toRows)
private def box27686_27_gram1889_run32 : Option (Grid 12) := box27686_27_gram1889_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1889_run32_eq : (box27686_27_gram1889_run0.bind (run row27686Orientation.signs 32 0x9032926132619631632132a0914063a996b898b691a561a5a67575a392a3987396739573a273217353717351a3414031a62186217621632132a0a940974086b996a561a5437587a375a370a3819398739573a2739273827391732173a07390737632547153717351a3414031a62132a0a94097409540914061a54375)) = box27686_27_gram1889_run32 := by decide +kernel

private def box27686_27_gram1889_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1889_run32.bind (run row27686Orientation.signs 30 0x9032926132619631632132a0914063a996b898b691a561a5a67575a392a3987396739573a273217353717351a3414031a62186217621632132a0a940))).map Grid.toRows)
private def box27686_27_gram1889_run64 : Option (Grid 12) := box27686_27_gram1889_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1889_run64_eq : (box27686_27_gram1889_run32.bind (run row27686Orientation.signs 30 0x9032926132619631632132a0914063a996b898b691a561a5a67575a392a3987396739573a273217353717351a3414031a62186217621632132a0a940)) = box27686_27_gram1889_run64 := by decide +kernel

private theorem box27686_27_gram1889_run : box27686_27_gram1888_left.bind (run row27686Orientation.signs 94 0x9032926132619631632132a0914063a996b898b691a561a5a67575a392a3987396739573a273217353717351a3414031a62186217621632132a0a940974086b996a561a5437587a375a370a3819398739573a2739273827391732173a07390737632547153717351a3414031a62132a0a94097409540914061a5437587a375a390a370a3a2732173a073765354715371a341543150314031a62132a0a94061a5a67575a3a2732173a0736372a47163715371437132717531703132a0) = box27686_27_gram1889_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0x9032926132619631632132a0914063a996b898b691a561a5a67575a392a3987396739573a273217353717351a3414031a62186217621632132a0a940974086b996a561a5437587a375a370a3819398739573a2739273827391732173a07390737632547153717351a3414031a62132a0a94097409540914061a5437587a375a390a370a3a2732173a073765354715371a341543150314031a62132a0a94061a5a67575a3a2732173a0736372a47163715371437132717531703132a0 box27686_27_gram1889_run0_eq (run_from_eq row27686Orientation.signs 32 30 0x9032926132619631632132a0914063a996b898b691a561a5a67575a392a3987396739573a273217353717351a3414031a62186217621632132a0a940974086b996a561a5437587a375a370a3819398739573a2739273827391732173a07390737632547153717351a3414031a62132a0a94097409540914061a54375 box27686_27_gram1889_run32_eq (box27686_27_gram1889_run64_eq))

def box27686_27_gram1889 : Tree 12 := .close 94 0x9032926132619631632132a0914063a996b898b691a561a5a67575a392a3987396739573a273217353717351a3414031a62186217621632132a0a940974086b996a561a5437587a375a370a3819398739573a2739273827391732173a07390737632547153717351a3414031a62132a0a94097409540914061a5437587a375a390a370a3a2732173a073765354715371a341543150314031a62132a0a94061a5a67575a3a2732173a0736372a47163715371437132717531703132a0
private theorem box27686_27_gram1889_checked : box27686_27_gram1889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1888_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1889_run (by decide +kernel)

private def box27686_27_gram1890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1888_right.bind (run row27686Orientation.signs 15 0xa27332a0a27332a0a273a073a34132a061a5a675a07375a1a47143717031))).map Grid.toRows)
private def box27686_27_gram1890_run0 : Option (Grid 12) := box27686_27_gram1890_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1890_run0_eq : (box27686_27_gram1888_right.bind (run row27686Orientation.signs 15 0xa27332a0a27332a0a273a073a34132a061a5a675a07375a1a47143717031)) = box27686_27_gram1890_run0 := by decide +kernel

private theorem box27686_27_gram1890_run : box27686_27_gram1888_right.bind (run row27686Orientation.signs 15 0xa27332a0a27332a0a273a073a34132a061a5a675a07375a1a47143717031) = box27686_27_gram1890_run0 :=
  box27686_27_gram1890_run0_eq

private def box27686_27_gram1890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1890_run0 0 0 3 7 (38196065456498) false).map Grid.toRows)
private def box27686_27_gram1890_left : Option (Grid 12) := box27686_27_gram1890_leftRows.map Grid.ofRows
private theorem box27686_27_gram1890_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1890_run0 0 0 3 7 (38196065456498) false = box27686_27_gram1890_left := by decide +kernel

private def box27686_27_gram1890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1890_run0 0 0 3 7 (38196065456498) true).map Grid.toRows)
private def box27686_27_gram1890_right : Option (Grid 12) := box27686_27_gram1890_rightRows.map Grid.ofRows
private theorem box27686_27_gram1890_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1890_run0 0 0 3 7 (38196065456498) true = box27686_27_gram1890_right := by decide +kernel

private def box27686_27_gram1891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1890_left.bind (run row27686Orientation.signs 32 0x96b898b6987396718621762186b996a561a59573827396719571a62132a0a9409740914061a5a67575a390a381939873a2739173217376a253714031a62132a0a9409740914043a761a587a375a390a3a2732173a073a3414031a62132a0a940a2732173a0734371703132a0))).map Grid.toRows)
private def box27686_27_gram1891_run0 : Option (Grid 12) := box27686_27_gram1891_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1891_run0_eq : (box27686_27_gram1890_left.bind (run row27686Orientation.signs 32 0x96b898b6987396718621762186b996a561a59573827396719571a62132a0a9409740914061a5a67575a390a381939873a2739173217376a253714031a62132a0a9409740914043a761a587a375a390a3a2732173a073a3414031a62132a0a940a2732173a0734371703132a0)) = box27686_27_gram1891_run0 := by decide +kernel

private def box27686_27_gram1891_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1891_run0.bind (run row27686Orientation.signs 22 0x96b898b6987396718621762186b996a561a59573827396719571a62132a0a9409740914061a5a67575a390a3))).map Grid.toRows)
private def box27686_27_gram1891_run32 : Option (Grid 12) := box27686_27_gram1891_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1891_run32_eq : (box27686_27_gram1891_run0.bind (run row27686Orientation.signs 22 0x96b898b6987396718621762186b996a561a59573827396719571a62132a0a9409740914061a5a67575a390a3)) = box27686_27_gram1891_run32 := by decide +kernel

private theorem box27686_27_gram1891_run : box27686_27_gram1890_left.bind (run row27686Orientation.signs 54 0x96b898b6987396718621762186b996a561a59573827396719571a62132a0a9409740914061a5a67575a390a381939873a2739173217376a253714031a62132a0a9409740914043a761a587a375a390a3a2732173a073a3414031a62132a0a940a2732173a0734371703132a0) = box27686_27_gram1891_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x96b898b6987396718621762186b996a561a59573827396719571a62132a0a9409740914061a5a67575a390a381939873a2739173217376a253714031a62132a0a9409740914043a761a587a375a390a3a2732173a073a3414031a62132a0a940a2732173a0734371703132a0 box27686_27_gram1891_run0_eq (box27686_27_gram1891_run32_eq)

def box27686_27_gram1891 : Tree 12 := .close 54 0x96b898b6987396718621762186b996a561a59573827396719571a62132a0a9409740914061a5a67575a390a381939873a2739173217376a253714031a62132a0a9409740914043a761a587a375a390a3a2732173a073a3414031a62132a0a940a2732173a0734371703132a0
private theorem box27686_27_gram1891_checked : box27686_27_gram1891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1890_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1891_run (by decide +kernel)

private def box27686_27_gram1892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1890_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967186217621632132a0974086b996a561a5a67590a381939873957382739173a621a94097409540914061a590a3a2732173a65376536352537154315031403132a0a94087a375a3a2735273a07363725371437132717531703132a0))).map Grid.toRows)
private def box27686_27_gram1892_run0 : Option (Grid 12) := box27686_27_gram1892_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1892_run0_eq : (box27686_27_gram1890_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967186217621632132a0974086b996a561a5a67590a381939873957382739173a621a94097409540914061a590a3a2732173a65376536352537154315031403132a0a94087a375a3a2735273a07363725371437132717531703132a0)) = box27686_27_gram1892_run0 := by decide +kernel

private def box27686_27_gram1892_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1892_run0.bind (run row27686Orientation.signs 17 0x63b8b39898b6967186217621632132a0974086b996a561a5a67590a3819398739573))).map Grid.toRows)
private def box27686_27_gram1892_run32 : Option (Grid 12) := box27686_27_gram1892_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1892_run32_eq : (box27686_27_gram1892_run0.bind (run row27686Orientation.signs 17 0x63b8b39898b6967186217621632132a0974086b996a561a5a67590a3819398739573)) = box27686_27_gram1892_run32 := by decide +kernel

private theorem box27686_27_gram1892_run : box27686_27_gram1890_right.bind (run row27686Orientation.signs 49 0x63b8b39898b6967186217621632132a0974086b996a561a5a67590a381939873957382739173a621a94097409540914061a590a3a2732173a65376536352537154315031403132a0a94087a375a3a2735273a07363725371437132717531703132a0) = box27686_27_gram1892_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63b8b39898b6967186217621632132a0974086b996a561a5a67590a381939873957382739173a621a94097409540914061a590a3a2732173a65376536352537154315031403132a0a94087a375a3a2735273a07363725371437132717531703132a0 box27686_27_gram1892_run0_eq (box27686_27_gram1892_run32_eq)

def box27686_27_gram1892 : Tree 12 := .close 49 0x63b8b39898b6967186217621632132a0974086b996a561a5a67590a381939873957382739173a621a94097409540914061a590a3a2732173a65376536352537154315031403132a0a94087a375a3a2735273a07363725371437132717531703132a0
private theorem box27686_27_gram1892_checked : box27686_27_gram1892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1890_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1892_run (by decide +kernel)

def box27686_27_gram1890 : Tree 12 := .split 15 0xa27332a0a27332a0a273a073a34132a061a5a675a07375a1a47143717031 3 7 (38196065456498) box27686_27_gram1891 box27686_27_gram1892
private theorem box27686_27_gram1890_checked : box27686_27_gram1890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1888_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1890_run box27686_27_gram1890_left_eq box27686_27_gram1890_right_eq box27686_27_gram1891_checked box27686_27_gram1892_checked

def box27686_27_gram1888 : Tree 12 := .split 39 0xa27332a0a27332a0a27332a090a3a27332a0a940a273a341403132a043a7a273a34132a0984043a775a38493a983a273a07380735371a3414031327084a743a798a387a375a370a3a471a051a341 1 7 (-106535309679835) box27686_27_gram1889 box27686_27_gram1890
private theorem box27686_27_gram1888_checked : box27686_27_gram1888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1882_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1888_run box27686_27_gram1888_left_eq box27686_27_gram1888_right_eq box27686_27_gram1889_checked box27686_27_gram1890_checked

def box27686_27_gram1882 : Tree 12 := .split 0 0x0 1 10 (152481891742644) box27686_27_gram1883 box27686_27_gram1888
theorem box27686_27_gram1882_checked : box27686_27_gram1882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1864_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1882_run box27686_27_gram1882_left_eq box27686_27_gram1882_right_eq box27686_27_gram1883_checked box27686_27_gram1888_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
