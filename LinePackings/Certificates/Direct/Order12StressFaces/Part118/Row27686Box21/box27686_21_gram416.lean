module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram415_left.bind (run row27686Orientation.signs 15 0x84718793849398719173974097414031327087a375a39143a37143717031))).map Grid.toRows)
private def box27686_21_gram416_run0 : Option (Grid 12) := box27686_21_gram416_run0Rows.map Grid.ofRows
private theorem box27686_21_gram416_run0_eq : (box27686_21_gram415_left.bind (run row27686Orientation.signs 15 0x84718793849398719173974097414031327087a375a39143a37143717031)) = box27686_21_gram416_run0 := by decide +kernel

private theorem box27686_21_gram416_run : box27686_21_gram415_left.bind (run row27686Orientation.signs 15 0x84718793849398719173974097414031327087a375a39143a37143717031) = box27686_21_gram416_run0 :=
  box27686_21_gram416_run0_eq

private def box27686_21_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram416_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram416_left : Option (Grid 12) := box27686_21_gram416_leftRows.map Grid.ofRows
private theorem box27686_21_gram416_left_eq : splitChild? row27686Orientation.signs box27686_21_gram416_run0 0 0 1 10 (150695091889019) false = box27686_21_gram416_left := by decide +kernel

private def box27686_21_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram416_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram416_right : Option (Grid 12) := box27686_21_gram416_rightRows.map Grid.ofRows
private theorem box27686_21_gram416_right_eq : splitChild? row27686Orientation.signs box27686_21_gram416_run0 0 0 1 10 (150695091889019) true = box27686_21_gram416_right := by decide +kernel

private def box27686_21_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram416_left.bind (run row27686Orientation.signs 6 0x98408493984080a3a041a471))).map Grid.toRows)
private def box27686_21_gram417_run0 : Option (Grid 12) := box27686_21_gram417_run0Rows.map Grid.ofRows
private theorem box27686_21_gram417_run0_eq : (box27686_21_gram416_left.bind (run row27686Orientation.signs 6 0x98408493984080a3a041a471)) = box27686_21_gram417_run0 := by decide +kernel

private theorem box27686_21_gram417_run : box27686_21_gram416_left.bind (run row27686Orientation.signs 6 0x98408493984080a3a041a471) = box27686_21_gram417_run0 :=
  box27686_21_gram417_run0_eq

private def box27686_21_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram417_run0 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram417_left : Option (Grid 12) := box27686_21_gram417_leftRows.map Grid.ofRows
private theorem box27686_21_gram417_left_eq : splitChild? row27686Orientation.signs box27686_21_gram417_run0 0 0 1 7 (-104969822908417) false = box27686_21_gram417_left := by decide +kernel

private def box27686_21_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram417_run0 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram417_right : Option (Grid 12) := box27686_21_gram417_rightRows.map Grid.ofRows
private theorem box27686_21_gram417_right_eq : splitChild? row27686Orientation.signs box27686_21_gram417_run0 0 0 1 7 (-104969822908417) true = box27686_21_gram417_right := by decide +kernel

private def box27686_21_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram417_left.bind (run row27686Orientation.signs 32 0xa3b9a3b8ba98b375ba93b793b573b375b79292a0a940b26597a392a390a3b573b781a940a9b8b7a8b19892738173ba81b398b1988793b19398739740b39890839873a27352739173a051a041804150415031403132709840974087a375a154a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_21_gram418_run0 : Option (Grid 12) := box27686_21_gram418_run0Rows.map Grid.ofRows
private theorem box27686_21_gram418_run0_eq : (box27686_21_gram417_left.bind (run row27686Orientation.signs 32 0xa3b9a3b8ba98b375ba93b793b573b375b79292a0a940b26597a392a390a3b573b781a940a9b8b7a8b19892738173ba81b398b1988793b19398739740b39890839873a27352739173a051a041804150415031403132709840974087a375a154a1a4718471a371537143717031)) = box27686_21_gram418_run0 := by decide +kernel

private def box27686_21_gram418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram418_run0.bind (run row27686Orientation.signs 22 0xa3b9a3b8ba98b375ba93b793b573b375b79292a0a940b26597a392a390a3b573b781a940a9b8b7a8b1989273))).map Grid.toRows)
private def box27686_21_gram418_run32 : Option (Grid 12) := box27686_21_gram418_run32Rows.map Grid.ofRows
private theorem box27686_21_gram418_run32_eq : (box27686_21_gram418_run0.bind (run row27686Orientation.signs 22 0xa3b9a3b8ba98b375ba93b793b573b375b79292a0a940b26597a392a390a3b573b781a940a9b8b7a8b1989273)) = box27686_21_gram418_run32 := by decide +kernel

private theorem box27686_21_gram418_run : box27686_21_gram417_left.bind (run row27686Orientation.signs 54 0xa3b9a3b8ba98b375ba93b793b573b375b79292a0a940b26597a392a390a3b573b781a940a9b8b7a8b19892738173ba81b398b1988793b19398739740b39890839873a27352739173a051a041804150415031403132709840974087a375a154a1a4718471a371537143717031) = box27686_21_gram418_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xa3b9a3b8ba98b375ba93b793b573b375b79292a0a940b26597a392a390a3b573b781a940a9b8b7a8b19892738173ba81b398b1988793b19398739740b39890839873a27352739173a051a041804150415031403132709840974087a375a154a1a4718471a371537143717031 box27686_21_gram418_run0_eq (box27686_21_gram418_run32_eq)

def box27686_21_gram418 : Tree 12 := .close 54 0xa3b9a3b8ba98b375ba93b793b573b375b79292a0a940b26597a392a390a3b573b781a940a9b8b7a8b19892738173ba81b398b1988793b19398739740b39890839873a27352739173a051a041804150415031403132709840974087a375a154a1a4718471a371537143717031
private theorem box27686_21_gram418_checked : box27686_21_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram417_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram418_run (by decide +kernel)

private def box27686_21_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram417_right.bind (run row27686Orientation.signs 21 0x6320b398b79487939873605297319740914052739043874150314031327087a375a1a371537143717031))).map Grid.toRows)
private def box27686_21_gram419_run0 : Option (Grid 12) := box27686_21_gram419_run0Rows.map Grid.ofRows
private theorem box27686_21_gram419_run0_eq : (box27686_21_gram417_right.bind (run row27686Orientation.signs 21 0x6320b398b79487939873605297319740914052739043874150314031327087a375a1a371537143717031)) = box27686_21_gram419_run0 := by decide +kernel

private theorem box27686_21_gram419_run : box27686_21_gram417_right.bind (run row27686Orientation.signs 21 0x6320b398b79487939873605297319740914052739043874150314031327087a375a1a371537143717031) = box27686_21_gram419_run0 :=
  box27686_21_gram419_run0_eq

private def box27686_21_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram419_run0 0 0 3 7 (-23524602819151) false).map Grid.toRows)
private def box27686_21_gram419_left : Option (Grid 12) := box27686_21_gram419_leftRows.map Grid.ofRows
private theorem box27686_21_gram419_left_eq : splitChild? row27686Orientation.signs box27686_21_gram419_run0 0 0 3 7 (-23524602819151) false = box27686_21_gram419_left := by decide +kernel

private def box27686_21_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram419_run0 0 0 3 7 (-23524602819151) true).map Grid.toRows)
private def box27686_21_gram419_right : Option (Grid 12) := box27686_21_gram419_rightRows.map Grid.ofRows
private theorem box27686_21_gram419_right_eq : splitChild? row27686Orientation.signs box27686_21_gram419_run0 0 0 3 7 (-23524602819151) true = box27686_21_gram419_right := by decide +kernel

private def box27686_21_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram419_left.bind (run row27686Orientation.signs 32 0x63b996b886b5b375b7a39673b5738573b3526352ba32b7327632b78185719621862192a0a940961063b9b398b19861a5b265b7948793b1939873b573a273927382735273917381732173a65376536352605263715371a04197315031327097409140b398b79487a375a3a983b78398735273a07350739043a37153714371973170313270))).map Grid.toRows)
private def box27686_21_gram420_run0 : Option (Grid 12) := box27686_21_gram420_run0Rows.map Grid.ofRows
private theorem box27686_21_gram420_run0_eq : (box27686_21_gram419_left.bind (run row27686Orientation.signs 32 0x63b996b886b5b375b7a39673b5738573b3526352ba32b7327632b78185719621862192a0a940961063b9b398b19861a5b265b7948793b1939873b573a273927382735273917381732173a65376536352605263715371a04197315031327097409140b398b79487a375a3a983b78398735273a07350739043a37153714371973170313270)) = box27686_21_gram420_run0 := by decide +kernel

private def box27686_21_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram420_run0.bind (run row27686Orientation.signs 32 0x63b996b886b5b375b7a39673b5738573b3526352ba32b7327632b78185719621862192a0a940961063b9b398b19861a5b265b7948793b1939873b573a273927382735273))).map Grid.toRows)
private def box27686_21_gram420_run32 : Option (Grid 12) := box27686_21_gram420_run32Rows.map Grid.ofRows
private theorem box27686_21_gram420_run32_eq : (box27686_21_gram420_run0.bind (run row27686Orientation.signs 32 0x63b996b886b5b375b7a39673b5738573b3526352ba32b7327632b78185719621862192a0a940961063b9b398b19861a5b265b7948793b1939873b573a273927382735273)) = box27686_21_gram420_run32 := by decide +kernel

private def box27686_21_gram420_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram420_run32.bind (run row27686Orientation.signs 2 0x63b996b8))).map Grid.toRows)
private def box27686_21_gram420_run64 : Option (Grid 12) := box27686_21_gram420_run64Rows.map Grid.ofRows
private theorem box27686_21_gram420_run64_eq : (box27686_21_gram420_run32.bind (run row27686Orientation.signs 2 0x63b996b8)) = box27686_21_gram420_run64 := by decide +kernel

private theorem box27686_21_gram420_run : box27686_21_gram419_left.bind (run row27686Orientation.signs 66 0x63b996b886b5b375b7a39673b5738573b3526352ba32b7327632b78185719621862192a0a940961063b9b398b19861a5b265b7948793b1939873b573a273927382735273917381732173a65376536352605263715371a04197315031327097409140b398b79487a375a3a983b78398735273a07350739043a37153714371973170313270) = box27686_21_gram420_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x63b996b886b5b375b7a39673b5738573b3526352ba32b7327632b78185719621862192a0a940961063b9b398b19861a5b265b7948793b1939873b573a273927382735273917381732173a65376536352605263715371a04197315031327097409140b398b79487a375a3a983b78398735273a07350739043a37153714371973170313270 box27686_21_gram420_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x63b996b886b5b375b7a39673b5738573b3526352ba32b7327632b78185719621862192a0a940961063b9b398b19861a5b265b7948793b1939873b573a273927382735273 box27686_21_gram420_run32_eq (box27686_21_gram420_run64_eq))

def box27686_21_gram420 : Tree 12 := .close 66 0x63b996b886b5b375b7a39673b5738573b3526352ba32b7327632b78185719621862192a0a940961063b9b398b19861a5b265b7948793b1939873b573a273927382735273917381732173a65376536352605263715371a04197315031327097409140b398b79487a375a3a983b78398735273a07350739043a37153714371973170313270
private theorem box27686_21_gram420_checked : box27686_21_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram419_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram420_run (by decide +kernel)

private def box27686_21_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram419_right.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a8b375b265b5738273b792ba3292a0a940b398b265879392839873b573a2738273527332709740b39887a375a3b7839873a073a37153717031))).map Grid.toRows)
private def box27686_21_gram421_run0 : Option (Grid 12) := box27686_21_gram421_run0Rows.map Grid.ofRows
private theorem box27686_21_gram421_run0_eq : (box27686_21_gram419_right.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a8b375b265b5738273b792ba3292a0a940b398b265879392839873b573a2738273527332709740b39887a375a3b7839873a073a37153717031)) = box27686_21_gram421_run0 := by decide +kernel

private def box27686_21_gram421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram421_run0.bind (run row27686Orientation.signs 1 0xb753))).map Grid.toRows)
private def box27686_21_gram421_run32 : Option (Grid 12) := box27686_21_gram421_run32Rows.map Grid.ofRows
private theorem box27686_21_gram421_run32_eq : (box27686_21_gram421_run0.bind (run row27686Orientation.signs 1 0xb753)) = box27686_21_gram421_run32 := by decide +kernel

private theorem box27686_21_gram421_run : box27686_21_gram419_right.bind (run row27686Orientation.signs 33 0xb753b562b732b7a8b2a8b375b265b5738273b792ba3292a0a940b398b265879392839873b573a2738273527332709740b39887a375a3b7839873a073a37153717031) = box27686_21_gram421_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb753b562b732b7a8b2a8b375b265b5738273b792ba3292a0a940b398b265879392839873b573a2738273527332709740b39887a375a3b7839873a073a37153717031 box27686_21_gram421_run0_eq (box27686_21_gram421_run32_eq)

def box27686_21_gram421 : Tree 12 := .close 33 0xb753b562b732b7a8b2a8b375b265b5738273b792ba3292a0a940b398b265879392839873b573a2738273527332709740b39887a375a3b7839873a073a37153717031
private theorem box27686_21_gram421_checked : box27686_21_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram419_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram421_run (by decide +kernel)

def box27686_21_gram419 : Tree 12 := .split 21 0x6320b398b79487939873605297319740914052739043874150314031327087a375a1a371537143717031 3 7 (-23524602819151) box27686_21_gram420 box27686_21_gram421
private theorem box27686_21_gram419_checked : box27686_21_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram417_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram419_run box27686_21_gram419_left_eq box27686_21_gram419_right_eq box27686_21_gram420_checked box27686_21_gram421_checked

def box27686_21_gram417 : Tree 12 := .split 6 0x98408493984080a3a041a471 1 7 (-104969822908417) box27686_21_gram418 box27686_21_gram419
private theorem box27686_21_gram417_checked : box27686_21_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram416_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram417_run box27686_21_gram417_left_eq box27686_21_gram417_right_eq box27686_21_gram418_checked box27686_21_gram419_checked

private def box27686_21_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram416_right.bind (run row27686Orientation.signs 4 0xa940984080a3a031))).map Grid.toRows)
private def box27686_21_gram422_run0 : Option (Grid 12) := box27686_21_gram422_run0Rows.map Grid.ofRows
private theorem box27686_21_gram422_run0_eq : (box27686_21_gram416_right.bind (run row27686Orientation.signs 4 0xa940984080a3a031)) = box27686_21_gram422_run0 := by decide +kernel

private theorem box27686_21_gram422_run : box27686_21_gram416_right.bind (run row27686Orientation.signs 4 0xa940984080a3a031) = box27686_21_gram422_run0 :=
  box27686_21_gram422_run0_eq

private def box27686_21_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram422_run0 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram422_left : Option (Grid 12) := box27686_21_gram422_leftRows.map Grid.ofRows
private theorem box27686_21_gram422_left_eq : splitChild? row27686Orientation.signs box27686_21_gram422_run0 0 0 1 7 (-104969822908417) false = box27686_21_gram422_left := by decide +kernel

private def box27686_21_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram422_run0 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram422_right : Option (Grid 12) := box27686_21_gram422_rightRows.map Grid.ofRows
private theorem box27686_21_gram422_right_eq : splitChild? row27686Orientation.signs box27686_21_gram422_run0 0 0 1 7 (-104969822908417) true = box27686_21_gram422_right := by decide +kernel

private def box27686_21_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram422_left.bind (run row27686Orientation.signs 32 0x73b5b795b7a397a3b573ba32b732b3a9a9b895b8b7a8b375b265b7a3b5738573ba81b7818571a940b7a8b398b1988793b193ba83908398739573527381738091537197409140b39875a380a387939873a27391735371a04140313270974087a390a3a983a973a07375a1a471a37143717031))).map Grid.toRows)
private def box27686_21_gram423_run0 : Option (Grid 12) := box27686_21_gram423_run0Rows.map Grid.ofRows
private theorem box27686_21_gram423_run0_eq : (box27686_21_gram422_left.bind (run row27686Orientation.signs 32 0x73b5b795b7a397a3b573ba32b732b3a9a9b895b8b7a8b375b265b7a3b5738573ba81b7818571a940b7a8b398b1988793b193ba83908398739573527381738091537197409140b39875a380a387939873a27391735371a04140313270974087a390a3a983a973a07375a1a471a37143717031)) = box27686_21_gram423_run0 := by decide +kernel

private def box27686_21_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram423_run0.bind (run row27686Orientation.signs 25 0x73b5b795b7a397a3b573ba32b732b3a9a9b895b8b7a8b375b265b7a3b5738573ba81b7818571a940b7a8b398b1988793b193))).map Grid.toRows)
private def box27686_21_gram423_run32 : Option (Grid 12) := box27686_21_gram423_run32Rows.map Grid.ofRows
private theorem box27686_21_gram423_run32_eq : (box27686_21_gram423_run0.bind (run row27686Orientation.signs 25 0x73b5b795b7a397a3b573ba32b732b3a9a9b895b8b7a8b375b265b7a3b5738573ba81b7818571a940b7a8b398b1988793b193)) = box27686_21_gram423_run32 := by decide +kernel

private theorem box27686_21_gram423_run : box27686_21_gram422_left.bind (run row27686Orientation.signs 57 0x73b5b795b7a397a3b573ba32b732b3a9a9b895b8b7a8b375b265b7a3b5738573ba81b7818571a940b7a8b398b1988793b193ba83908398739573527381738091537197409140b39875a380a387939873a27391735371a04140313270974087a390a3a983a973a07375a1a471a37143717031) = box27686_21_gram423_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x73b5b795b7a397a3b573ba32b732b3a9a9b895b8b7a8b375b265b7a3b5738573ba81b7818571a940b7a8b398b1988793b193ba83908398739573527381738091537197409140b39875a380a387939873a27391735371a04140313270974087a390a3a983a973a07375a1a471a37143717031 box27686_21_gram423_run0_eq (box27686_21_gram423_run32_eq)

def box27686_21_gram423 : Tree 12 := .close 57 0x73b5b795b7a397a3b573ba32b732b3a9a9b895b8b7a8b375b265b7a3b5738573ba81b7818571a940b7a8b398b1988793b193ba83908398739573527381738091537197409140b39875a380a387939873a27391735371a04140313270974087a390a3a983a973a07375a1a471a37143717031
private theorem box27686_21_gram423_checked : box27686_21_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram422_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram423_run (by decide +kernel)

private def box27686_21_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram422_right.bind (run row27686Orientation.signs 32 0x926596a392a3a953a65363b995b6b375b573b79263529610b39861a5b265b79492a390a39873b5739573a27352739173a653635260525041973192a032a0a940974091406320b398b79490a3b78392839873a273527360529731a031503140313270a9409740914087a35273a07387a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_21_gram424_run0 : Option (Grid 12) := box27686_21_gram424_run0Rows.map Grid.ofRows
private theorem box27686_21_gram424_run0_eq : (box27686_21_gram422_right.bind (run row27686Orientation.signs 32 0x926596a392a3a953a65363b995b6b375b573b79263529610b39861a5b265b79492a390a39873b5739573a27352739173a653635260525041973192a032a0a940974091406320b398b79490a3b78392839873a273527360529731a031503140313270a9409740914087a35273a07387a175a1a471a371537143717031)) = box27686_21_gram424_run0 := by decide +kernel

private def box27686_21_gram424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram424_run0.bind (run row27686Orientation.signs 30 0x926596a392a3a953a65363b995b6b375b573b79263529610b39861a5b265b79492a390a39873b5739573a27352739173a653635260525041973192a0))).map Grid.toRows)
private def box27686_21_gram424_run32 : Option (Grid 12) := box27686_21_gram424_run32Rows.map Grid.ofRows
private theorem box27686_21_gram424_run32_eq : (box27686_21_gram424_run0.bind (run row27686Orientation.signs 30 0x926596a392a3a953a65363b995b6b375b573b79263529610b39861a5b265b79492a390a39873b5739573a27352739173a653635260525041973192a0)) = box27686_21_gram424_run32 := by decide +kernel

private theorem box27686_21_gram424_run : box27686_21_gram422_right.bind (run row27686Orientation.signs 62 0x926596a392a3a953a65363b995b6b375b573b79263529610b39861a5b265b79492a390a39873b5739573a27352739173a653635260525041973192a032a0a940974091406320b398b79490a3b78392839873a273527360529731a031503140313270a9409740914087a35273a07387a175a1a471a371537143717031) = box27686_21_gram424_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x926596a392a3a953a65363b995b6b375b573b79263529610b39861a5b265b79492a390a39873b5739573a27352739173a653635260525041973192a032a0a940974091406320b398b79490a3b78392839873a273527360529731a031503140313270a9409740914087a35273a07387a175a1a471a371537143717031 box27686_21_gram424_run0_eq (box27686_21_gram424_run32_eq)

def box27686_21_gram424 : Tree 12 := .close 62 0x926596a392a3a953a65363b995b6b375b573b79263529610b39861a5b265b79492a390a39873b5739573a27352739173a653635260525041973192a032a0a940974091406320b398b79490a3b78392839873a273527360529731a031503140313270a9409740914087a35273a07387a175a1a471a371537143717031
private theorem box27686_21_gram424_checked : box27686_21_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram422_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram424_run (by decide +kernel)

def box27686_21_gram422 : Tree 12 := .split 4 0xa940984080a3a031 1 7 (-104969822908417) box27686_21_gram423 box27686_21_gram424
private theorem box27686_21_gram422_checked : box27686_21_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram416_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram422_run box27686_21_gram422_left_eq box27686_21_gram422_right_eq box27686_21_gram423_checked box27686_21_gram424_checked

def box27686_21_gram416 : Tree 12 := .split 15 0x84718793849398719173974097414031327087a375a39143a37143717031 1 10 (150695091889019) box27686_21_gram417 box27686_21_gram422
theorem box27686_21_gram416_checked : box27686_21_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram415_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram416_run box27686_21_gram416_left_eq box27686_21_gram416_right_eq box27686_21_gram417_checked box27686_21_gram422_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
