module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram921_right.bind (run row27686Orientation.signs 3 0x327053717031))).map Grid.toRows)
private def box27686_30_gram933_run0 : Option (Grid 12) := box27686_30_gram933_run0Rows.map Grid.ofRows
private theorem box27686_30_gram933_run0_eq : (box27686_30_gram921_right.bind (run row27686Orientation.signs 3 0x327053717031)) = box27686_30_gram933_run0 := by decide +kernel

private theorem box27686_30_gram933_run : box27686_30_gram921_right.bind (run row27686Orientation.signs 3 0x327053717031) = box27686_30_gram933_run0 :=
  box27686_30_gram933_run0_eq

private def box27686_30_gram933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram933_run0 0 0 1 10 (130499680364681) false).map Grid.toRows)
private def box27686_30_gram933_left : Option (Grid 12) := box27686_30_gram933_leftRows.map Grid.ofRows
private theorem box27686_30_gram933_left_eq : splitChild? row27686Orientation.signs box27686_30_gram933_run0 0 0 1 10 (130499680364681) false = box27686_30_gram933_left := by decide +kernel

private def box27686_30_gram933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram933_run0 0 0 1 10 (130499680364681) true).map Grid.toRows)
private def box27686_30_gram933_right : Option (Grid 12) := box27686_30_gram933_rightRows.map Grid.ofRows
private theorem box27686_30_gram933_right_eq : splitChild? row27686Orientation.signs box27686_30_gram933_run0 0 0 1 10 (130499680364681) true = box27686_30_gram933_right := by decide +kernel

private def box27686_30_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram933_left.bind (run row27686Orientation.signs 8 0x632060525371a6755273507375a1a471))).map Grid.toRows)
private def box27686_30_gram934_run0 : Option (Grid 12) := box27686_30_gram934_run0Rows.map Grid.ofRows
private theorem box27686_30_gram934_run0_eq : (box27686_30_gram933_left.bind (run row27686Orientation.signs 8 0x632060525371a6755273507375a1a471)) = box27686_30_gram934_run0 := by decide +kernel

private theorem box27686_30_gram934_run : box27686_30_gram933_left.bind (run row27686Orientation.signs 8 0x632060525371a6755273507375a1a471) = box27686_30_gram934_run0 :=
  box27686_30_gram934_run0_eq

private def box27686_30_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram934_run0 0 0 3 7 (4211157207408) false).map Grid.toRows)
private def box27686_30_gram934_left : Option (Grid 12) := box27686_30_gram934_leftRows.map Grid.ofRows
private theorem box27686_30_gram934_left_eq : splitChild? row27686Orientation.signs box27686_30_gram934_run0 0 0 3 7 (4211157207408) false = box27686_30_gram934_left := by decide +kernel

private def box27686_30_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram934_run0 0 0 3 7 (4211157207408) true).map Grid.toRows)
private def box27686_30_gram934_right : Option (Grid 12) := box27686_30_gram934_rightRows.map Grid.ofRows
private theorem box27686_30_gram934_right_eq : splitChild? row27686Orientation.signs box27686_30_gram934_run0 0 0 3 7 (4211157207408) true = box27686_30_gram934_right := by decide +kernel

private def box27686_30_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram934_left.bind (run row27686Orientation.signs 29 0x9840a6757632847161a590a38493a98381738073a6537653635287a1a94098405273807384714031327084a787a3a0739143a371537143717031))).map Grid.toRows)
private def box27686_30_gram935_run0 : Option (Grid 12) := box27686_30_gram935_run0Rows.map Grid.ofRows
private theorem box27686_30_gram935_run0_eq : (box27686_30_gram934_left.bind (run row27686Orientation.signs 29 0x9840a6757632847161a590a38493a98381738073a6537653635287a1a94098405273807384714031327084a787a3a0739143a371537143717031)) = box27686_30_gram935_run0 := by decide +kernel

private theorem box27686_30_gram935_run : box27686_30_gram934_left.bind (run row27686Orientation.signs 29 0x9840a6757632847161a590a38493a98381738073a6537653635287a1a94098405273807384714031327084a787a3a0739143a371537143717031) = box27686_30_gram935_run0 :=
  box27686_30_gram935_run0_eq

private def box27686_30_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram935_run0 0 0 1 7 (-80399494131144) false).map Grid.toRows)
private def box27686_30_gram935_left : Option (Grid 12) := box27686_30_gram935_leftRows.map Grid.ofRows
private theorem box27686_30_gram935_left_eq : splitChild? row27686Orientation.signs box27686_30_gram935_run0 0 0 1 7 (-80399494131144) false = box27686_30_gram935_left := by decide +kernel

private def box27686_30_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram935_run0 0 0 1 7 (-80399494131144) true).map Grid.toRows)
private def box27686_30_gram935_right : Option (Grid 12) := box27686_30_gram935_rightRows.map Grid.ofRows
private theorem box27686_30_gram935_right_eq : splitChild? row27686Orientation.signs box27686_30_gram935_run0 0 0 1 7 (-80399494131144) true = box27686_30_gram935_right := by decide +kernel

private def box27686_30_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram935_left.bind (run row27686Orientation.signs 32 0x93a898b696a5957498a397839573a6539843635284715471537186213270a94086b961a597a387a396a382a3a983a2738273527381732173a073a653635275a19671a471a371637153714371874197317031))).map Grid.toRows)
private def box27686_30_gram936_run0 : Option (Grid 12) := box27686_30_gram936_run0Rows.map Grid.ofRows
private theorem box27686_30_gram936_run0_eq : (box27686_30_gram935_left.bind (run row27686Orientation.signs 32 0x93a898b696a5957498a397839573a6539843635284715471537186213270a94086b961a597a387a396a382a3a983a2738273527381732173a073a653635275a19671a471a371637153714371874197317031)) = box27686_30_gram936_run0 := by decide +kernel

private def box27686_30_gram936_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram936_run0.bind (run row27686Orientation.signs 9 0x93a898b696a5957498a397839573a6539843))).map Grid.toRows)
private def box27686_30_gram936_run32 : Option (Grid 12) := box27686_30_gram936_run32Rows.map Grid.ofRows
private theorem box27686_30_gram936_run32_eq : (box27686_30_gram936_run0.bind (run row27686Orientation.signs 9 0x93a898b696a5957498a397839573a6539843)) = box27686_30_gram936_run32 := by decide +kernel

private theorem box27686_30_gram936_run : box27686_30_gram935_left.bind (run row27686Orientation.signs 41 0x93a898b696a5957498a397839573a6539843635284715471537186213270a94086b961a597a387a396a382a3a983a2738273527381732173a073a653635275a19671a471a371637153714371874197317031) = box27686_30_gram936_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x93a898b696a5957498a397839573a6539843635284715471537186213270a94086b961a597a387a396a382a3a983a2738273527381732173a073a653635275a19671a471a371637153714371874197317031 box27686_30_gram936_run0_eq (box27686_30_gram936_run32_eq)

def box27686_30_gram936 : Tree 12 := .close 41 0x93a898b696a5957498a397839573a6539843635284715471537186213270a94086b961a597a387a396a382a3a983a2738273527381732173a073a653635275a19671a471a371637153714371874197317031
private theorem box27686_30_gram936_checked : box27686_30_gram936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram935_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram936_run (by decide +kernel)

private def box27686_30_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram935_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a68596a398738573a6536352857153718741973186213270a94086b961a5a67587a396a382a38493a983a2738273527381732173a073a6539143635287a175a19671a471a37163715371437197317031))).map Grid.toRows)
private def box27686_30_gram937_run0 : Option (Grid 12) := box27686_30_gram937_run0Rows.map Grid.ofRows
private theorem box27686_30_gram937_run0_eq : (box27686_30_gram935_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a68596a398738573a6536352857153718741973186213270a94086b961a5a67587a396a382a38493a983a2738273527381732173a073a6539143635287a175a19671a471a37163715371437197317031)) = box27686_30_gram937_run0 := by decide +kernel

private def box27686_30_gram937_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram937_run0.bind (run row27686Orientation.signs 11 0x63a996b898b6a68596a398738573a653635285715371))).map Grid.toRows)
private def box27686_30_gram937_run32 : Option (Grid 12) := box27686_30_gram937_run32Rows.map Grid.ofRows
private theorem box27686_30_gram937_run32_eq : (box27686_30_gram937_run0.bind (run row27686Orientation.signs 11 0x63a996b898b6a68596a398738573a653635285715371)) = box27686_30_gram937_run32 := by decide +kernel

private theorem box27686_30_gram937_run : box27686_30_gram935_right.bind (run row27686Orientation.signs 43 0x63a996b898b6a68596a398738573a6536352857153718741973186213270a94086b961a5a67587a396a382a38493a983a2738273527381732173a073a6539143635287a175a19671a471a37163715371437197317031) = box27686_30_gram937_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63a996b898b6a68596a398738573a6536352857153718741973186213270a94086b961a5a67587a396a382a38493a983a2738273527381732173a073a6539143635287a175a19671a471a37163715371437197317031 box27686_30_gram937_run0_eq (box27686_30_gram937_run32_eq)

def box27686_30_gram937 : Tree 12 := .close 43 0x63a996b898b6a68596a398738573a6536352857153718741973186213270a94086b961a5a67587a396a382a38493a983a2738273527381732173a073a6539143635287a175a19671a471a37163715371437197317031
private theorem box27686_30_gram937_checked : box27686_30_gram937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram935_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram937_run (by decide +kernel)

def box27686_30_gram935 : Tree 12 := .split 29 0x9840a6757632847161a590a38493a98381738073a6537653635287a1a94098405273807384714031327084a787a3a0739143a371537143717031 1 7 (-80399494131144) box27686_30_gram936 box27686_30_gram937
private theorem box27686_30_gram935_checked : box27686_30_gram935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram934_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram935_run box27686_30_gram935_left_eq box27686_30_gram935_right_eq box27686_30_gram936_checked box27686_30_gram937_checked

private def box27686_30_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram934_right.bind (run row27686Orientation.signs 32 0x96b88621984082738173807387a18471a94061a590a38493a9838173a6537653635287a1a9409810527381732173807397314031327087a3a0739143a37143717031))).map Grid.toRows)
private def box27686_30_gram938_run0 : Option (Grid 12) := box27686_30_gram938_run0Rows.map Grid.ofRows
private theorem box27686_30_gram938_run0_eq : (box27686_30_gram934_right.bind (run row27686Orientation.signs 32 0x96b88621984082738173807387a18471a94061a590a38493a9838173a6537653635287a1a9409810527381732173807397314031327087a3a0739143a37143717031)) = box27686_30_gram938_run0 := by decide +kernel

private def box27686_30_gram938_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram938_run0.bind (run row27686Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box27686_30_gram938_run32 : Option (Grid 12) := box27686_30_gram938_run32Rows.map Grid.ofRows
private theorem box27686_30_gram938_run32_eq : (box27686_30_gram938_run0.bind (run row27686Orientation.signs 1 0x96b8)) = box27686_30_gram938_run32 := by decide +kernel

private theorem box27686_30_gram938_run : box27686_30_gram934_right.bind (run row27686Orientation.signs 33 0x96b88621984082738173807387a18471a94061a590a38493a9838173a6537653635287a1a9409810527381732173807397314031327087a3a0739143a37143717031) = box27686_30_gram938_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x96b88621984082738173807387a18471a94061a590a38493a9838173a6537653635287a1a9409810527381732173807397314031327087a3a0739143a37143717031 box27686_30_gram938_run0_eq (box27686_30_gram938_run32_eq)

private def box27686_30_gram938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram938_run32 0 0 1 7 (-80399494131144) false).map Grid.toRows)
private def box27686_30_gram938_left : Option (Grid 12) := box27686_30_gram938_leftRows.map Grid.ofRows
private theorem box27686_30_gram938_left_eq : splitChild? row27686Orientation.signs box27686_30_gram938_run32 0 0 1 7 (-80399494131144) false = box27686_30_gram938_left := by decide +kernel

private def box27686_30_gram938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram938_run32 0 0 1 7 (-80399494131144) true).map Grid.toRows)
private def box27686_30_gram938_right : Option (Grid 12) := box27686_30_gram938_rightRows.map Grid.ofRows
private theorem box27686_30_gram938_right_eq : splitChild? row27686Orientation.signs box27686_30_gram938_run32 0 0 1 7 (-80399494131144) true = box27686_30_gram938_right := by decide +kernel

private def box27686_30_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram938_left.bind (run row27686Orientation.signs 28 0x98b698a3968398436352847153718621a94086b996a561a587a396a395a382a3a983a273a653954375a19671a4715471a371637153714371))).map Grid.toRows)
private def box27686_30_gram939_run0 : Option (Grid 12) := box27686_30_gram939_run0Rows.map Grid.ofRows
private theorem box27686_30_gram939_run0_eq : (box27686_30_gram938_left.bind (run row27686Orientation.signs 28 0x98b698a3968398436352847153718621a94086b996a561a587a396a395a382a3a983a273a653954375a19671a4715471a371637153714371)) = box27686_30_gram939_run0 := by decide +kernel

private theorem box27686_30_gram939_run : box27686_30_gram938_left.bind (run row27686Orientation.signs 28 0x98b698a3968398436352847153718621a94086b996a561a587a396a395a382a3a983a273a653954375a19671a4715471a371637153714371) = box27686_30_gram939_run0 :=
  box27686_30_gram939_run0_eq

def box27686_30_gram939 : Tree 12 := .close 28 0x98b698a3968398436352847153718621a94086b996a561a587a396a395a382a3a983a273a653954375a19671a4715471a371637153714371
private theorem box27686_30_gram939_checked : box27686_30_gram939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram938_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram939_run (by decide +kernel)

private def box27686_30_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram938_right.bind (run row27686Orientation.signs 32 0x98b698a396839873635296715371973186213270a94086b961a587a396a382a3a983a2738273527381732173a073a65376539143635287a175a19671a471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram940_run0 : Option (Grid 12) := box27686_30_gram940_run0Rows.map Grid.ofRows
private theorem box27686_30_gram940_run0_eq : (box27686_30_gram938_right.bind (run row27686Orientation.signs 32 0x98b698a396839873635296715371973186213270a94086b961a587a396a382a3a983a2738273527381732173a073a65376539143635287a175a19671a471a3716371537143717031)) = box27686_30_gram940_run0 := by decide +kernel

private def box27686_30_gram940_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram940_run0.bind (run row27686Orientation.signs 4 0x98b698a396839873))).map Grid.toRows)
private def box27686_30_gram940_run32 : Option (Grid 12) := box27686_30_gram940_run32Rows.map Grid.ofRows
private theorem box27686_30_gram940_run32_eq : (box27686_30_gram940_run0.bind (run row27686Orientation.signs 4 0x98b698a396839873)) = box27686_30_gram940_run32 := by decide +kernel

private theorem box27686_30_gram940_run : box27686_30_gram938_right.bind (run row27686Orientation.signs 36 0x98b698a396839873635296715371973186213270a94086b961a587a396a382a3a983a2738273527381732173a073a65376539143635287a175a19671a471a3716371537143717031) = box27686_30_gram940_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x98b698a396839873635296715371973186213270a94086b961a587a396a382a3a983a2738273527381732173a073a65376539143635287a175a19671a471a3716371537143717031 box27686_30_gram940_run0_eq (box27686_30_gram940_run32_eq)

def box27686_30_gram940 : Tree 12 := .close 36 0x98b698a396839873635296715371973186213270a94086b961a587a396a382a3a983a2738273527381732173a073a65376539143635287a175a19671a471a3716371537143717031
private theorem box27686_30_gram940_checked : box27686_30_gram940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram938_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram940_run (by decide +kernel)

def box27686_30_gram938 : Tree 12 := .split 33 0x96b88621984082738173807387a18471a94061a590a38493a9838173a6537653635287a1a9409810527381732173807397314031327087a3a0739143a37143717031 1 7 (-80399494131144) box27686_30_gram939 box27686_30_gram940
private theorem box27686_30_gram938_checked : box27686_30_gram938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram934_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram938_run box27686_30_gram938_left_eq box27686_30_gram938_right_eq box27686_30_gram939_checked box27686_30_gram940_checked

def box27686_30_gram934 : Tree 12 := .split 8 0x632060525371a6755273507375a1a471 3 7 (4211157207408) box27686_30_gram935 box27686_30_gram938
private theorem box27686_30_gram934_checked : box27686_30_gram934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram933_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram934_run box27686_30_gram934_left_eq box27686_30_gram934_right_eq box27686_30_gram935_checked box27686_30_gram938_checked

private def box27686_30_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram933_right.bind (run row27686Orientation.signs 9 0x6320605284a787a35273507375a1a471a371))).map Grid.toRows)
private def box27686_30_gram941_run0 : Option (Grid 12) := box27686_30_gram941_run0Rows.map Grid.ofRows
private theorem box27686_30_gram941_run0_eq : (box27686_30_gram933_right.bind (run row27686Orientation.signs 9 0x6320605284a787a35273507375a1a471a371)) = box27686_30_gram941_run0 := by decide +kernel

private theorem box27686_30_gram941_run : box27686_30_gram933_right.bind (run row27686Orientation.signs 9 0x6320605284a787a35273507375a1a471a371) = box27686_30_gram941_run0 :=
  box27686_30_gram941_run0_eq

private def box27686_30_gram941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram941_run0 0 0 3 7 (4211157207408) false).map Grid.toRows)
private def box27686_30_gram941_left : Option (Grid 12) := box27686_30_gram941_leftRows.map Grid.ofRows
private theorem box27686_30_gram941_left_eq : splitChild? row27686Orientation.signs box27686_30_gram941_run0 0 0 3 7 (4211157207408) false = box27686_30_gram941_left := by decide +kernel

private def box27686_30_gram941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram941_run0 0 0 3 7 (4211157207408) true).map Grid.toRows)
private def box27686_30_gram941_right : Option (Grid 12) := box27686_30_gram941_rightRows.map Grid.ofRows
private theorem box27686_30_gram941_right_eq : splitChild? row27686Orientation.signs box27686_30_gram941_run0 0 0 3 7 (4211157207408) true = box27686_30_gram941_right := by decide +kernel

private def box27686_30_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram941_left.bind (run row27686Orientation.signs 26 0x87a13270a94090a352738173763287a1705150316352537140313270a94087a375a35273a07350739143a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram942_run0 : Option (Grid 12) := box27686_30_gram942_run0Rows.map Grid.ofRows
private theorem box27686_30_gram942_run0_eq : (box27686_30_gram941_left.bind (run row27686Orientation.signs 26 0x87a13270a94090a352738173763287a1705150316352537140313270a94087a375a35273a07350739143a3715371437170313270)) = box27686_30_gram942_run0 := by decide +kernel

private theorem box27686_30_gram942_run : box27686_30_gram941_left.bind (run row27686Orientation.signs 26 0x87a13270a94090a352738173763287a1705150316352537140313270a94087a375a35273a07350739143a3715371437170313270) = box27686_30_gram942_run0 :=
  box27686_30_gram942_run0_eq

private def box27686_30_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram942_run0 0 0 1 7 (-80399494131144) false).map Grid.toRows)
private def box27686_30_gram942_left : Option (Grid 12) := box27686_30_gram942_leftRows.map Grid.ofRows
private theorem box27686_30_gram942_left_eq : splitChild? row27686Orientation.signs box27686_30_gram942_run0 0 0 1 7 (-80399494131144) false = box27686_30_gram942_left := by decide +kernel

private def box27686_30_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram942_run0 0 0 1 7 (-80399494131144) true).map Grid.toRows)
private def box27686_30_gram942_right : Option (Grid 12) := box27686_30_gram942_rightRows.map Grid.ofRows
private theorem box27686_30_gram942_right_eq : splitChild? row27686Orientation.signs box27686_30_gram942_run0 0 0 1 7 (-80399494131144) true = box27686_30_gram942_right := by decide +kernel

private def box27686_30_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram942_left.bind (run row27686Orientation.signs 32 0x96b898b6987396736352763263715371862176213270974086b961a596a375a390a398738273527381732173a073a6536352763287a182a1967153717051503140313270a9409840974061a5a67587a375a390a3a273527381732173a0738073a6537653635275a1a4718471a37163715371437197317031))).map Grid.toRows)
private def box27686_30_gram943_run0 : Option (Grid 12) := box27686_30_gram943_run0Rows.map Grid.ofRows
private theorem box27686_30_gram943_run0_eq : (box27686_30_gram942_left.bind (run row27686Orientation.signs 32 0x96b898b6987396736352763263715371862176213270974086b961a596a375a390a398738273527381732173a073a6536352763287a182a1967153717051503140313270a9409840974061a5a67587a375a390a3a273527381732173a0738073a6537653635275a1a4718471a37163715371437197317031)) = box27686_30_gram943_run0 := by decide +kernel

private def box27686_30_gram943_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram943_run0.bind (run row27686Orientation.signs 28 0x96b898b6987396736352763263715371862176213270974086b961a596a375a390a398738273527381732173a073a6536352763287a182a1))).map Grid.toRows)
private def box27686_30_gram943_run32 : Option (Grid 12) := box27686_30_gram943_run32Rows.map Grid.ofRows
private theorem box27686_30_gram943_run32_eq : (box27686_30_gram943_run0.bind (run row27686Orientation.signs 28 0x96b898b6987396736352763263715371862176213270974086b961a596a375a390a398738273527381732173a073a6536352763287a182a1)) = box27686_30_gram943_run32 := by decide +kernel

private theorem box27686_30_gram943_run : box27686_30_gram942_left.bind (run row27686Orientation.signs 60 0x96b898b6987396736352763263715371862176213270974086b961a596a375a390a398738273527381732173a073a6536352763287a182a1967153717051503140313270a9409840974061a5a67587a375a390a3a273527381732173a0738073a6537653635275a1a4718471a37163715371437197317031) = box27686_30_gram943_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x96b898b6987396736352763263715371862176213270974086b961a596a375a390a398738273527381732173a073a6536352763287a182a1967153717051503140313270a9409840974061a5a67587a375a390a3a273527381732173a0738073a6537653635275a1a4718471a37163715371437197317031 box27686_30_gram943_run0_eq (box27686_30_gram943_run32_eq)

def box27686_30_gram943 : Tree 12 := .close 60 0x96b898b6987396736352763263715371862176213270974086b961a596a375a390a398738273527381732173a073a6536352763287a182a1967153717051503140313270a9409840974061a5a67587a375a390a3a273527381732173a0738073a6537653635275a1a4718471a37163715371437197317031
private theorem box27686_30_gram943_checked : box27686_30_gram943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram942_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram943_run (by decide +kernel)

private def box27686_30_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram942_right.bind (run row27686Orientation.signs 32 0x63a996b898b698739652a621862192a0a9409740954086b961a596a392a390a39873a2738273527381732173a0735073a6539543635287a196715471537170519731503140313270a940984061a5a67587a375a352738173a07380735073a6537653914375a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram944_run0 : Option (Grid 12) := box27686_30_gram944_run0Rows.map Grid.ofRows
private theorem box27686_30_gram944_run0_eq : (box27686_30_gram942_right.bind (run row27686Orientation.signs 32 0x63a996b898b698739652a621862192a0a9409740954086b961a596a392a390a39873a2738273527381732173a0735073a6539543635287a196715471537170519731503140313270a940984061a5a67587a375a352738173a07380735073a6537653914375a1a4718471a3716371537143717031)) = box27686_30_gram944_run0 := by decide +kernel

private def box27686_30_gram944_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram944_run0.bind (run row27686Orientation.signs 26 0x63a996b898b698739652a621862192a0a9409740954086b961a596a392a390a39873a2738273527381732173a0735073a6539543))).map Grid.toRows)
private def box27686_30_gram944_run32 : Option (Grid 12) := box27686_30_gram944_run32Rows.map Grid.ofRows
private theorem box27686_30_gram944_run32_eq : (box27686_30_gram944_run0.bind (run row27686Orientation.signs 26 0x63a996b898b698739652a621862192a0a9409740954086b961a596a392a390a39873a2738273527381732173a0735073a6539543)) = box27686_30_gram944_run32 := by decide +kernel

private theorem box27686_30_gram944_run : box27686_30_gram942_right.bind (run row27686Orientation.signs 58 0x63a996b898b698739652a621862192a0a9409740954086b961a596a392a390a39873a2738273527381732173a0735073a6539543635287a196715471537170519731503140313270a940984061a5a67587a375a352738173a07380735073a6537653914375a1a4718471a3716371537143717031) = box27686_30_gram944_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x63a996b898b698739652a621862192a0a9409740954086b961a596a392a390a39873a2738273527381732173a0735073a6539543635287a196715471537170519731503140313270a940984061a5a67587a375a352738173a07380735073a6537653914375a1a4718471a3716371537143717031 box27686_30_gram944_run0_eq (box27686_30_gram944_run32_eq)

def box27686_30_gram944 : Tree 12 := .close 58 0x63a996b898b698739652a621862192a0a9409740954086b961a596a392a390a39873a2738273527381732173a0735073a6539543635287a196715471537170519731503140313270a940984061a5a67587a375a352738173a07380735073a6537653914375a1a4718471a3716371537143717031
private theorem box27686_30_gram944_checked : box27686_30_gram944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram942_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram944_run (by decide +kernel)

def box27686_30_gram942 : Tree 12 := .split 26 0x87a13270a94090a352738173763287a1705150316352537140313270a94087a375a35273a07350739143a3715371437170313270 1 7 (-80399494131144) box27686_30_gram943 box27686_30_gram944
private theorem box27686_30_gram942_checked : box27686_30_gram942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram941_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram942_run box27686_30_gram942_left_eq box27686_30_gram942_right_eq box27686_30_gram943_checked box27686_30_gram944_checked

private def box27686_30_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram941_right.bind (run row27686Orientation.signs 7 0x87a1527340313270914343717031))).map Grid.toRows)
private def box27686_30_gram945_run0 : Option (Grid 12) := box27686_30_gram945_run0Rows.map Grid.ofRows
private theorem box27686_30_gram945_run0_eq : (box27686_30_gram941_right.bind (run row27686Orientation.signs 7 0x87a1527340313270914343717031)) = box27686_30_gram945_run0 := by decide +kernel

private theorem box27686_30_gram945_run : box27686_30_gram941_right.bind (run row27686Orientation.signs 7 0x87a1527340313270914343717031) = box27686_30_gram945_run0 :=
  box27686_30_gram945_run0_eq

private def box27686_30_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram945_run0 0 0 1 7 (-80399494131144) false).map Grid.toRows)
private def box27686_30_gram945_left : Option (Grid 12) := box27686_30_gram945_leftRows.map Grid.ofRows
private theorem box27686_30_gram945_left_eq : splitChild? row27686Orientation.signs box27686_30_gram945_run0 0 0 1 7 (-80399494131144) false = box27686_30_gram945_left := by decide +kernel

private def box27686_30_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram945_run0 0 0 1 7 (-80399494131144) true).map Grid.toRows)
private def box27686_30_gram945_right : Option (Grid 12) := box27686_30_gram945_rightRows.map Grid.ofRows
private theorem box27686_30_gram945_right_eq : splitChild? row27686Orientation.signs box27686_30_gram945_run0 0 0 1 7 (-80399494131144) true = box27686_30_gram945_right := by decide +kernel

private def box27686_30_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram945_left.bind (run row27686Orientation.signs 32 0x98b69683987363528621974086b961a596a398738273527381732173a6536352967140313270a9409840974061a5a67587a380a35273a073a65376539043635275a1a4718471a37163715371437197317031))).map Grid.toRows)
private def box27686_30_gram946_run0 : Option (Grid 12) := box27686_30_gram946_run0Rows.map Grid.ofRows
private theorem box27686_30_gram946_run0_eq : (box27686_30_gram945_left.bind (run row27686Orientation.signs 32 0x98b69683987363528621974086b961a596a398738273527381732173a6536352967140313270a9409840974061a5a67587a380a35273a073a65376539043635275a1a4718471a37163715371437197317031)) = box27686_30_gram946_run0 := by decide +kernel

private def box27686_30_gram946_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram946_run0.bind (run row27686Orientation.signs 9 0x98b69683987363528621974086b961a596a3))).map Grid.toRows)
private def box27686_30_gram946_run32 : Option (Grid 12) := box27686_30_gram946_run32Rows.map Grid.ofRows
private theorem box27686_30_gram946_run32_eq : (box27686_30_gram946_run0.bind (run row27686Orientation.signs 9 0x98b69683987363528621974086b961a596a3)) = box27686_30_gram946_run32 := by decide +kernel

private theorem box27686_30_gram946_run : box27686_30_gram945_left.bind (run row27686Orientation.signs 41 0x98b69683987363528621974086b961a596a398738273527381732173a6536352967140313270a9409840974061a5a67587a380a35273a073a65376539043635275a1a4718471a37163715371437197317031) = box27686_30_gram946_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b69683987363528621974086b961a596a398738273527381732173a6536352967140313270a9409840974061a5a67587a380a35273a073a65376539043635275a1a4718471a37163715371437197317031 box27686_30_gram946_run0_eq (box27686_30_gram946_run32_eq)

def box27686_30_gram946 : Tree 12 := .close 41 0x98b69683987363528621974086b961a596a398738273527381732173a6536352967140313270a9409840974061a5a67587a380a35273a073a65376539043635275a1a4718471a37163715371437197317031
private theorem box27686_30_gram946_checked : box27686_30_gram946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram945_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram946_run (by decide +kernel)

private def box27686_30_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram945_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a67575a3987396526352862192a03270a9409740954086b961a596a392a390a39873a2738273527381732173a0735073a65395436352763287a1967154715371705197419731503140313270a940984061a5a67587a375a352738173a0738073a653765391439043635287a175a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram947_run0 : Option (Grid 12) := box27686_30_gram947_run0Rows.map Grid.ofRows
private theorem box27686_30_gram947_run0_eq : (box27686_30_gram945_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a67575a3987396526352862192a03270a9409740954086b961a596a392a390a39873a2738273527381732173a0735073a65395436352763287a1967154715371705197419731503140313270a940984061a5a67587a375a352738173a0738073a653765391439043635287a175a1a4718471a3716371537143717031)) = box27686_30_gram947_run0 := by decide +kernel

private def box27686_30_gram947_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram947_run0.bind (run row27686Orientation.signs 32 0x63a996b898b6a67575a3987396526352862192a03270a9409740954086b961a596a392a390a39873a2738273527381732173a0735073a65395436352763287a19671))).map Grid.toRows)
private def box27686_30_gram947_run32 : Option (Grid 12) := box27686_30_gram947_run32Rows.map Grid.ofRows
private theorem box27686_30_gram947_run32_eq : (box27686_30_gram947_run0.bind (run row27686Orientation.signs 32 0x63a996b898b6a67575a3987396526352862192a03270a9409740954086b961a596a392a390a39873a2738273527381732173a0735073a65395436352763287a19671)) = box27686_30_gram947_run32 := by decide +kernel

private def box27686_30_gram947_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram947_run32.bind (run row27686Orientation.signs 1 0x63a9))).map Grid.toRows)
private def box27686_30_gram947_run64 : Option (Grid 12) := box27686_30_gram947_run64Rows.map Grid.ofRows
private theorem box27686_30_gram947_run64_eq : (box27686_30_gram947_run32.bind (run row27686Orientation.signs 1 0x63a9)) = box27686_30_gram947_run64 := by decide +kernel

private theorem box27686_30_gram947_run : box27686_30_gram945_right.bind (run row27686Orientation.signs 65 0x63a996b898b6a67575a3987396526352862192a03270a9409740954086b961a596a392a390a39873a2738273527381732173a0735073a65395436352763287a1967154715371705197419731503140313270a940984061a5a67587a375a352738173a0738073a653765391439043635287a175a1a4718471a3716371537143717031) = box27686_30_gram947_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x63a996b898b6a67575a3987396526352862192a03270a9409740954086b961a596a392a390a39873a2738273527381732173a0735073a65395436352763287a1967154715371705197419731503140313270a940984061a5a67587a375a352738173a0738073a653765391439043635287a175a1a4718471a3716371537143717031 box27686_30_gram947_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x63a996b898b6a67575a3987396526352862192a03270a9409740954086b961a596a392a390a39873a2738273527381732173a0735073a65395436352763287a19671 box27686_30_gram947_run32_eq (box27686_30_gram947_run64_eq))

def box27686_30_gram947 : Tree 12 := .close 65 0x63a996b898b6a67575a3987396526352862192a03270a9409740954086b961a596a392a390a39873a2738273527381732173a0735073a65395436352763287a1967154715371705197419731503140313270a940984061a5a67587a375a352738173a0738073a653765391439043635287a175a1a4718471a3716371537143717031
private theorem box27686_30_gram947_checked : box27686_30_gram947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram945_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram947_run (by decide +kernel)

def box27686_30_gram945 : Tree 12 := .split 7 0x87a1527340313270914343717031 1 7 (-80399494131144) box27686_30_gram946 box27686_30_gram947
private theorem box27686_30_gram945_checked : box27686_30_gram945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram941_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram945_run box27686_30_gram945_left_eq box27686_30_gram945_right_eq box27686_30_gram946_checked box27686_30_gram947_checked

def box27686_30_gram941 : Tree 12 := .split 9 0x6320605284a787a35273507375a1a471a371 3 7 (4211157207408) box27686_30_gram942 box27686_30_gram945
private theorem box27686_30_gram941_checked : box27686_30_gram941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram933_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram941_run box27686_30_gram941_left_eq box27686_30_gram941_right_eq box27686_30_gram942_checked box27686_30_gram945_checked

def box27686_30_gram933 : Tree 12 := .split 3 0x327053717031 1 10 (130499680364681) box27686_30_gram934 box27686_30_gram941
theorem box27686_30_gram933_checked : box27686_30_gram933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram921_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram933_run box27686_30_gram933_left_eq box27686_30_gram933_right_eq box27686_30_gram934_checked box27686_30_gram941_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
