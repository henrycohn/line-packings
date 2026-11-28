module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram401_left.bind (run row27686Orientation.signs 19 0x98408493a9409840914080a3849380919741a04198318431403187a375a3a0739143a3714371))).map Grid.toRows)
private def box27686_20_gram402_run0 : Option (Grid 12) := box27686_20_gram402_run0Rows.map Grid.ofRows
private theorem box27686_20_gram402_run0_eq : (box27686_20_gram401_left.bind (run row27686Orientation.signs 19 0x98408493a9409840914080a3849380919741a04198318431403187a375a3a0739143a3714371)) = box27686_20_gram402_run0 := by decide +kernel

private theorem box27686_20_gram402_run : box27686_20_gram401_left.bind (run row27686Orientation.signs 19 0x98408493a9409840914080a3849380919741a04198318431403187a375a3a0739143a3714371) = box27686_20_gram402_run0 :=
  box27686_20_gram402_run0_eq

private def box27686_20_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram402_run0 0 0 1 7 (-104582511931713) false).map Grid.toRows)
private def box27686_20_gram402_left : Option (Grid 12) := box27686_20_gram402_leftRows.map Grid.ofRows
private theorem box27686_20_gram402_left_eq : splitChild? row27686Orientation.signs box27686_20_gram402_run0 0 0 1 7 (-104582511931713) false = box27686_20_gram402_left := by decide +kernel

private def box27686_20_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram402_run0 0 0 1 7 (-104582511931713) true).map Grid.toRows)
private def box27686_20_gram402_right : Option (Grid 12) := box27686_20_gram402_rightRows.map Grid.ofRows
private theorem box27686_20_gram402_right_eq : splitChild? row27686Orientation.signs box27686_20_gram402_run0 0 0 1 7 (-104582511931713) true = box27686_20_gram402_right := by decide +kernel

private def box27686_20_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram402_left.bind (run row27686Orientation.signs 32 0x4173734143b9b375b793b375b793b573b732b375b265b573b792b26597a392a3b57392a0a9b8b7a8ba81b781b398b1988793b193a97398739273917381739740b39887939873a27352739043a041403132709840974087a3807375a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_20_gram403_run0 : Option (Grid 12) := box27686_20_gram403_run0Rows.map Grid.ofRows
private theorem box27686_20_gram403_run0_eq : (box27686_20_gram402_left.bind (run row27686Orientation.signs 32 0x4173734143b9b375b793b375b793b573b732b375b265b573b792b26597a392a3b57392a0a9b8b7a8ba81b781b398b1988793b193a97398739273917381739740b39887939873a27352739043a041403132709840974087a3807375a1a4718471a371537143717031)) = box27686_20_gram403_run0 := by decide +kernel

private def box27686_20_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram403_run0.bind (run row27686Orientation.signs 20 0x4173734143b9b375b793b375b793b573b732b375b265b573b792b26597a392a3b57392a0a9b8b7a8))).map Grid.toRows)
private def box27686_20_gram403_run32 : Option (Grid 12) := box27686_20_gram403_run32Rows.map Grid.ofRows
private theorem box27686_20_gram403_run32_eq : (box27686_20_gram403_run0.bind (run row27686Orientation.signs 20 0x4173734143b9b375b793b375b793b573b732b375b265b573b792b26597a392a3b57392a0a9b8b7a8)) = box27686_20_gram403_run32 := by decide +kernel

private theorem box27686_20_gram403_run : box27686_20_gram402_left.bind (run row27686Orientation.signs 52 0x4173734143b9b375b793b375b793b573b732b375b265b573b792b26597a392a3b57392a0a9b8b7a8ba81b781b398b1988793b193a97398739273917381739740b39887939873a27352739043a041403132709840974087a3807375a1a4718471a371537143717031) = box27686_20_gram403_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x4173734143b9b375b793b375b793b573b732b375b265b573b792b26597a392a3b57392a0a9b8b7a8ba81b781b398b1988793b193a97398739273917381739740b39887939873a27352739043a041403132709840974087a3807375a1a4718471a371537143717031 box27686_20_gram403_run0_eq (box27686_20_gram403_run32_eq)

def box27686_20_gram403 : Tree 12 := .close 52 0x4173734143b9b375b793b375b793b573b732b375b265b573b792b26597a392a3b57392a0a9b8b7a8ba81b781b398b1988793b193a97398739273917381739740b39887939873a27352739043a041403132709840974087a3807375a1a4718471a371537143717031
private theorem box27686_20_gram403_checked : box27686_20_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram402_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram403_run (by decide +kernel)

private def box27686_20_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram402_right.bind (run row27686Orientation.signs 32 0xb794b783973191406320b39887939083987360528041974080a384939873a273927352739173a0415031403132709840974087a380a38493a07375a1a4718471a37163715371437197317031))).map Grid.toRows)
private def box27686_20_gram404_run0 : Option (Grid 12) := box27686_20_gram404_run0Rows.map Grid.ofRows
private theorem box27686_20_gram404_run0_eq : (box27686_20_gram402_right.bind (run row27686Orientation.signs 32 0xb794b783973191406320b39887939083987360528041974080a384939873a273927352739173a0415031403132709840974087a380a38493a07375a1a4718471a37163715371437197317031)) = box27686_20_gram404_run0 := by decide +kernel

private def box27686_20_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram404_run0.bind (run row27686Orientation.signs 6 0xb794b783973191406320b398))).map Grid.toRows)
private def box27686_20_gram404_run32 : Option (Grid 12) := box27686_20_gram404_run32Rows.map Grid.ofRows
private theorem box27686_20_gram404_run32_eq : (box27686_20_gram404_run0.bind (run row27686Orientation.signs 6 0xb794b783973191406320b398)) = box27686_20_gram404_run32 := by decide +kernel

private theorem box27686_20_gram404_run : box27686_20_gram402_right.bind (run row27686Orientation.signs 38 0xb794b783973191406320b39887939083987360528041974080a384939873a273927352739173a0415031403132709840974087a380a38493a07375a1a4718471a37163715371437197317031) = box27686_20_gram404_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb794b783973191406320b39887939083987360528041974080a384939873a273927352739173a0415031403132709840974087a380a38493a07375a1a4718471a37163715371437197317031 box27686_20_gram404_run0_eq (box27686_20_gram404_run32_eq)

private def box27686_20_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram404_run32 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram404_left : Option (Grid 12) := box27686_20_gram404_leftRows.map Grid.ofRows
private theorem box27686_20_gram404_left_eq : splitChild? row27686Orientation.signs box27686_20_gram404_run32 0 0 1 10 (150397822255976) false = box27686_20_gram404_left := by decide +kernel

private def box27686_20_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram404_run32 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram404_right : Option (Grid 12) := box27686_20_gram404_rightRows.map Grid.ofRows
private theorem box27686_20_gram404_right_eq : splitChild? row27686Orientation.signs box27686_20_gram404_run32 0 0 1 10 (150397822255976) true = box27686_20_gram404_right := by decide +kernel

private def box27686_20_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram404_left.bind (run row27686Orientation.signs 12 0xb794973192a0a9409140908380a36052a041527375a1a471))).map Grid.toRows)
private def box27686_20_gram405_run0 : Option (Grid 12) := box27686_20_gram405_run0Rows.map Grid.ofRows
private theorem box27686_20_gram405_run0_eq : (box27686_20_gram404_left.bind (run row27686Orientation.signs 12 0xb794973192a0a9409140908380a36052a041527375a1a471)) = box27686_20_gram405_run0 := by decide +kernel

private theorem box27686_20_gram405_run : box27686_20_gram404_left.bind (run row27686Orientation.signs 12 0xb794973192a0a9409140908380a36052a041527375a1a471) = box27686_20_gram405_run0 :=
  box27686_20_gram405_run0_eq

private def box27686_20_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram405_run0 0 0 3 7 (-23992780567392) false).map Grid.toRows)
private def box27686_20_gram405_left : Option (Grid 12) := box27686_20_gram405_leftRows.map Grid.ofRows
private theorem box27686_20_gram405_left_eq : splitChild? row27686Orientation.signs box27686_20_gram405_run0 0 0 3 7 (-23992780567392) false = box27686_20_gram405_left := by decide +kernel

private def box27686_20_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram405_run0 0 0 3 7 (-23992780567392) true).map Grid.toRows)
private def box27686_20_gram405_right : Option (Grid 12) := box27686_20_gram405_rightRows.map Grid.ofRows
private theorem box27686_20_gram405_right_eq : splitChild? row27686Orientation.signs box27686_20_gram405_run0 0 0 3 7 (-23992780567392) true = box27686_20_gram405_right := by decide +kernel

private def box27686_20_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram405_left.bind (run row27686Orientation.signs 32 0x219696b561a592659673b5739573927391736173b76352637653b3526352a63276329740914063b9b7a8b39895b6b375b265b79487939873b573a27352732173b7926352ba3253719731403192a03270a940974091409610b39861a5b265b79487a375a39873b573a273927352739173a073a65390436352a37153714371973170313270))).map Grid.toRows)
private def box27686_20_gram406_run0 : Option (Grid 12) := box27686_20_gram406_run0Rows.map Grid.ofRows
private theorem box27686_20_gram406_run0_eq : (box27686_20_gram405_left.bind (run row27686Orientation.signs 32 0x219696b561a592659673b5739573927391736173b76352637653b3526352a63276329740914063b9b7a8b39895b6b375b265b79487939873b573a27352732173b7926352ba3253719731403192a03270a940974091409610b39861a5b265b79487a375a39873b573a273927352739173a073a65390436352a37153714371973170313270)) = box27686_20_gram406_run0 := by decide +kernel

private def box27686_20_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram406_run0.bind (run row27686Orientation.signs 32 0x219696b561a592659673b5739573927391736173b76352637653b3526352a63276329740914063b9b7a8b39895b6b375b265b79487939873b573a27352732173b7926352))).map Grid.toRows)
private def box27686_20_gram406_run32 : Option (Grid 12) := box27686_20_gram406_run32Rows.map Grid.ofRows
private theorem box27686_20_gram406_run32_eq : (box27686_20_gram406_run0.bind (run row27686Orientation.signs 32 0x219696b561a592659673b5739573927391736173b76352637653b3526352a63276329740914063b9b7a8b39895b6b375b265b79487939873b573a27352732173b7926352)) = box27686_20_gram406_run32 := by decide +kernel

private def box27686_20_gram406_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram406_run32.bind (run row27686Orientation.signs 2 0x219696b5))).map Grid.toRows)
private def box27686_20_gram406_run64 : Option (Grid 12) := box27686_20_gram406_run64Rows.map Grid.ofRows
private theorem box27686_20_gram406_run64_eq : (box27686_20_gram406_run32.bind (run row27686Orientation.signs 2 0x219696b5)) = box27686_20_gram406_run64 := by decide +kernel

private theorem box27686_20_gram406_run : box27686_20_gram405_left.bind (run row27686Orientation.signs 66 0x219696b561a592659673b5739573927391736173b76352637653b3526352a63276329740914063b9b7a8b39895b6b375b265b79487939873b573a27352732173b7926352ba3253719731403192a03270a940974091409610b39861a5b265b79487a375a39873b573a273927352739173a073a65390436352a37153714371973170313270) = box27686_20_gram406_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x219696b561a592659673b5739573927391736173b76352637653b3526352a63276329740914063b9b7a8b39895b6b375b265b79487939873b573a27352732173b7926352ba3253719731403192a03270a940974091409610b39861a5b265b79487a375a39873b573a273927352739173a073a65390436352a37153714371973170313270 box27686_20_gram406_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x219696b561a592659673b5739573927391736173b76352637653b3526352a63276329740914063b9b7a8b39895b6b375b265b79487939873b573a27352732173b7926352 box27686_20_gram406_run32_eq (box27686_20_gram406_run64_eq))

def box27686_20_gram406 : Tree 12 := .close 66 0x219696b561a592659673b5739573927391736173b76352637653b3526352a63276329740914063b9b7a8b39895b6b375b265b79487939873b573a27352732173b7926352ba3253719731403192a03270a940974091409610b39861a5b265b79487a375a39873b573a273927352739173a073a65390436352a37153714371973170313270
private theorem box27686_20_gram406_checked : box27686_20_gram406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram405_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram406_run (by decide +kernel)

private def box27686_20_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram405_right.bind (run row27686Orientation.signs 32 0x63a9a9b896b8a3b8ba9898b6a6b586b5b3759673b57385736352ba32b732763285718621961063b9a9b8b7a8b39861a5b375b26587939873b5738273527381732173a6537653b7926352ba32327097409610b39861a5b26587a39873b573a273927352739173a6536352a37170313270))).map Grid.toRows)
private def box27686_20_gram407_run0 : Option (Grid 12) := box27686_20_gram407_run0Rows.map Grid.ofRows
private theorem box27686_20_gram407_run0_eq : (box27686_20_gram405_right.bind (run row27686Orientation.signs 32 0x63a9a9b896b8a3b8ba9898b6a6b586b5b3759673b57385736352ba32b732763285718621961063b9a9b8b7a8b39861a5b375b26587939873b5738273527381732173a6537653b7926352ba32327097409610b39861a5b26587a39873b573a273927352739173a6536352a37170313270)) = box27686_20_gram407_run0 := by decide +kernel

private def box27686_20_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram407_run0.bind (run row27686Orientation.signs 24 0x63a9a9b896b8a3b8ba9898b6a6b586b5b3759673b57385736352ba32b732763285718621961063b9a9b8b7a8b39861a5))).map Grid.toRows)
private def box27686_20_gram407_run32 : Option (Grid 12) := box27686_20_gram407_run32Rows.map Grid.ofRows
private theorem box27686_20_gram407_run32_eq : (box27686_20_gram407_run0.bind (run row27686Orientation.signs 24 0x63a9a9b896b8a3b8ba9898b6a6b586b5b3759673b57385736352ba32b732763285718621961063b9a9b8b7a8b39861a5)) = box27686_20_gram407_run32 := by decide +kernel

private theorem box27686_20_gram407_run : box27686_20_gram405_right.bind (run row27686Orientation.signs 56 0x63a9a9b896b8a3b8ba9898b6a6b586b5b3759673b57385736352ba32b732763285718621961063b9a9b8b7a8b39861a5b375b26587939873b5738273527381732173a6537653b7926352ba32327097409610b39861a5b26587a39873b573a273927352739173a6536352a37170313270) = box27686_20_gram407_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63a9a9b896b8a3b8ba9898b6a6b586b5b3759673b57385736352ba32b732763285718621961063b9a9b8b7a8b39861a5b375b26587939873b5738273527381732173a6537653b7926352ba32327097409610b39861a5b26587a39873b573a273927352739173a6536352a37170313270 box27686_20_gram407_run0_eq (box27686_20_gram407_run32_eq)

def box27686_20_gram407 : Tree 12 := .close 56 0x63a9a9b896b8a3b8ba9898b6a6b586b5b3759673b57385736352ba32b732763285718621961063b9a9b8b7a8b39861a5b375b26587939873b5738273527381732173a6537653b7926352ba32327097409610b39861a5b26587a39873b573a273927352739173a6536352a37170313270
private theorem box27686_20_gram407_checked : box27686_20_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram405_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram407_run (by decide +kernel)

def box27686_20_gram405 : Tree 12 := .split 12 0xb794973192a0a9409140908380a36052a041527375a1a471 3 7 (-23992780567392) box27686_20_gram406 box27686_20_gram407
private theorem box27686_20_gram405_checked : box27686_20_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram404_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram405_run box27686_20_gram405_left_eq box27686_20_gram405_right_eq box27686_20_gram406_checked box27686_20_gram407_checked

private def box27686_20_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram404_right.bind (run row27686Orientation.signs 32 0x7153536232a063b9b375b7939673b573a2735273b792769263527632962192a032a0a9409610b39861a5a675b375b79492a390a39873a27352732173a653b792635260525371a0415041973192a032a0a9409140b26587a392a390a3a983b573a273527375a1a471a371a041))).map Grid.toRows)
private def box27686_20_gram408_run0 : Option (Grid 12) := box27686_20_gram408_run0Rows.map Grid.ofRows
private theorem box27686_20_gram408_run0_eq : (box27686_20_gram404_right.bind (run row27686Orientation.signs 32 0x7153536232a063b9b375b7939673b573a2735273b792769263527632962192a032a0a9409610b39861a5a675b375b79492a390a39873a27352732173a653b792635260525371a0415041973192a032a0a9409140b26587a392a390a3a983b573a273527375a1a471a371a041)) = box27686_20_gram408_run0 := by decide +kernel

private def box27686_20_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram408_run0.bind (run row27686Orientation.signs 22 0x7153536232a063b9b375b7939673b573a2735273b792769263527632962192a032a0a9409610b39861a5a675))).map Grid.toRows)
private def box27686_20_gram408_run32 : Option (Grid 12) := box27686_20_gram408_run32Rows.map Grid.ofRows
private theorem box27686_20_gram408_run32_eq : (box27686_20_gram408_run0.bind (run row27686Orientation.signs 22 0x7153536232a063b9b375b7939673b573a2735273b792769263527632962192a032a0a9409610b39861a5a675)) = box27686_20_gram408_run32 := by decide +kernel

private theorem box27686_20_gram408_run : box27686_20_gram404_right.bind (run row27686Orientation.signs 54 0x7153536232a063b9b375b7939673b573a2735273b792769263527632962192a032a0a9409610b39861a5a675b375b79492a390a39873a27352732173a653b792635260525371a0415041973192a032a0a9409140b26587a392a390a3a983b573a273527375a1a471a371a041) = box27686_20_gram408_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x7153536232a063b9b375b7939673b573a2735273b792769263527632962192a032a0a9409610b39861a5a675b375b79492a390a39873a27352732173a653b792635260525371a0415041973192a032a0a9409140b26587a392a390a3a983b573a273527375a1a471a371a041 box27686_20_gram408_run0_eq (box27686_20_gram408_run32_eq)

def box27686_20_gram408 : Tree 12 := .close 54 0x7153536232a063b9b375b7939673b573a2735273b792769263527632962192a032a0a9409610b39861a5a675b375b79492a390a39873a27352732173a653b792635260525371a0415041973192a032a0a9409140b26587a392a390a3a983b573a273527375a1a471a371a041
private theorem box27686_20_gram408_checked : box27686_20_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram404_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram408_run (by decide +kernel)

def box27686_20_gram404 : Tree 12 := .split 38 0xb794b783973191406320b39887939083987360528041974080a384939873a273927352739173a0415031403132709840974087a380a38493a07375a1a4718471a37163715371437197317031 1 10 (150397822255976) box27686_20_gram405 box27686_20_gram408
private theorem box27686_20_gram404_checked : box27686_20_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram402_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram404_run box27686_20_gram404_left_eq box27686_20_gram404_right_eq box27686_20_gram405_checked box27686_20_gram408_checked

def box27686_20_gram402 : Tree 12 := .split 19 0x98408493a9409840914080a3849380919741a04198318431403187a375a3a0739143a3714371 1 7 (-104582511931713) box27686_20_gram403 box27686_20_gram404
theorem box27686_20_gram402_checked : box27686_20_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram401_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram402_run box27686_20_gram402_left_eq box27686_20_gram402_right_eq box27686_20_gram403_checked box27686_20_gram404_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
