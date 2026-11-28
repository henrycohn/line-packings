module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

/-! # Gram checks for row 19941 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_20_gram91_run : box19941_20_gram77_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram77_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram77_right

private def box19941_20_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram77_right 0 0 1 11 (58767201607448) false).map Grid.toRows)
private def box19941_20_gram91_left : Option (Grid 12) := box19941_20_gram91_leftRows.map Grid.ofRows
private theorem box19941_20_gram91_left_eq : splitChild? row19941Orientation.signs box19941_20_gram77_right 0 0 1 11 (58767201607448) false = box19941_20_gram91_left := by decide +kernel

private def box19941_20_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram77_right 0 0 1 11 (58767201607448) true).map Grid.toRows)
private def box19941_20_gram91_right : Option (Grid 12) := box19941_20_gram91_rightRows.map Grid.ofRows
private theorem box19941_20_gram91_right_eq : splitChild? row19941Orientation.signs box19941_20_gram77_right 0 0 1 11 (58767201607448) true = box19941_20_gram91_right := by decide +kernel

private def box19941_20_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram91_left.bind (run row19941Orientation.signs 7 0xb073705175baa5b1a1b4b051b731))).map Grid.toRows)
private def box19941_20_gram92_run0 : Option (Grid 12) := box19941_20_gram92_run0Rows.map Grid.ofRows
private theorem box19941_20_gram92_run0_eq : (box19941_20_gram91_left.bind (run row19941Orientation.signs 7 0xb073705175baa5b1a1b4b051b731)) = box19941_20_gram92_run0 := by decide +kernel

private theorem box19941_20_gram92_run : box19941_20_gram91_left.bind (run row19941Orientation.signs 7 0xb073705175baa5b1a1b4b051b731) = box19941_20_gram92_run0 :=
  box19941_20_gram92_run0_eq

private def box19941_20_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram92_run0 0 0 3 11 (-127490167093845) false).map Grid.toRows)
private def box19941_20_gram92_left : Option (Grid 12) := box19941_20_gram92_leftRows.map Grid.ofRows
private theorem box19941_20_gram92_left_eq : splitChild? row19941Orientation.signs box19941_20_gram92_run0 0 0 3 11 (-127490167093845) false = box19941_20_gram92_left := by decide +kernel

private def box19941_20_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram92_run0 0 0 3 11 (-127490167093845) true).map Grid.toRows)
private def box19941_20_gram92_right : Option (Grid 12) := box19941_20_gram92_rightRows.map Grid.ofRows
private theorem box19941_20_gram92_right_eq : splitChild? row19941Orientation.signs box19941_20_gram92_run0 0 0 3 11 (-127490167093845) true = box19941_20_gram92_right := by decide +kernel

private def box19941_20_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram92_left.bind (run row19941Orientation.signs 32 0x86942153b652605265326351b25164b061b0b6802130321086942153b652605265326351b25164b061b0b6802130321086942153b652b25164b0213032102153b65260526532b671b25161b0632060526532b67184b06320612053104310605250b140b1b031b073705174ba71bab731))).map Grid.toRows)
private def box19941_20_gram93_run0 : Option (Grid 12) := box19941_20_gram93_run0Rows.map Grid.ofRows
private theorem box19941_20_gram93_run0_eq : (box19941_20_gram92_left.bind (run row19941Orientation.signs 32 0x86942153b652605265326351b25164b061b0b6802130321086942153b652605265326351b25164b061b0b6802130321086942153b652b25164b0213032102153b65260526532b671b25161b0632060526532b67184b06320612053104310605250b140b1b031b073705174ba71bab731)) = box19941_20_gram93_run0 := by decide +kernel

private def box19941_20_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram93_run0.bind (run row19941Orientation.signs 24 0x86942153b652605265326351b25164b061b0b6802130321086942153b652605265326351b25164b061b0b68021303210))).map Grid.toRows)
private def box19941_20_gram93_run32 : Option (Grid 12) := box19941_20_gram93_run32Rows.map Grid.ofRows
private theorem box19941_20_gram93_run32_eq : (box19941_20_gram93_run0.bind (run row19941Orientation.signs 24 0x86942153b652605265326351b25164b061b0b6802130321086942153b652605265326351b25164b061b0b68021303210)) = box19941_20_gram93_run32 := by decide +kernel

private theorem box19941_20_gram93_run : box19941_20_gram92_left.bind (run row19941Orientation.signs 56 0x86942153b652605265326351b25164b061b0b6802130321086942153b652605265326351b25164b061b0b6802130321086942153b652b25164b0213032102153b65260526532b671b25161b0632060526532b67184b06320612053104310605250b140b1b031b073705174ba71bab731) = box19941_20_gram93_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x86942153b652605265326351b25164b061b0b6802130321086942153b652605265326351b25164b061b0b6802130321086942153b652b25164b0213032102153b65260526532b671b25161b0632060526532b67184b06320612053104310605250b140b1b031b073705174ba71bab731 box19941_20_gram93_run0_eq (box19941_20_gram93_run32_eq)

private def box19941_20_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram93_run32 0 0 4 11 (58767201607448) false).map Grid.toRows)
private def box19941_20_gram93_left : Option (Grid 12) := box19941_20_gram93_leftRows.map Grid.ofRows
private theorem box19941_20_gram93_left_eq : splitChild? row19941Orientation.signs box19941_20_gram93_run32 0 0 4 11 (58767201607448) false = box19941_20_gram93_left := by decide +kernel

private def box19941_20_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram93_run32 0 0 4 11 (58767201607448) true).map Grid.toRows)
private def box19941_20_gram93_right : Option (Grid 12) := box19941_20_gram93_rightRows.map Grid.ofRows
private theorem box19941_20_gram93_right_eq : splitChild? row19941Orientation.signs box19941_20_gram93_run32 0 0 4 11 (58767201607448) true = box19941_20_gram93_right := by decide +kernel

private def box19941_20_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram93_left.bind (run row19941Orientation.signs 32 0xb680b6408694b05450626052653264b160b1b6a1635161b0b680321061b4869421536052653264b1b6a16351534184b061b0b680a1b461b48694b65260526532a6b154b143b140b16351b25184b064b061b0b68021303210))).map Grid.toRows)
private def box19941_20_gram94_run0 : Option (Grid 12) := box19941_20_gram94_run0Rows.map Grid.ofRows
private theorem box19941_20_gram94_run0_eq : (box19941_20_gram93_left.bind (run row19941Orientation.signs 32 0xb680b6408694b05450626052653264b160b1b6a1635161b0b680321061b4869421536052653264b1b6a16351534184b061b0b680a1b461b48694b65260526532a6b154b143b140b16351b25184b064b061b0b68021303210)) = box19941_20_gram94_run0 := by decide +kernel

private def box19941_20_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram94_run0.bind (run row19941Orientation.signs 12 0xb680b6408694b05450626052653264b160b1b6a1635161b0))).map Grid.toRows)
private def box19941_20_gram94_run32 : Option (Grid 12) := box19941_20_gram94_run32Rows.map Grid.ofRows
private theorem box19941_20_gram94_run32_eq : (box19941_20_gram94_run0.bind (run row19941Orientation.signs 12 0xb680b6408694b05450626052653264b160b1b6a1635161b0)) = box19941_20_gram94_run32 := by decide +kernel

private theorem box19941_20_gram94_run : box19941_20_gram93_left.bind (run row19941Orientation.signs 44 0xb680b6408694b05450626052653264b160b1b6a1635161b0b680321061b4869421536052653264b1b6a16351534184b061b0b680a1b461b48694b65260526532a6b154b143b140b16351b25184b064b061b0b68021303210) = box19941_20_gram94_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0xb680b6408694b05450626052653264b160b1b6a1635161b0b680321061b4869421536052653264b1b6a16351534184b061b0b680a1b461b48694b65260526532a6b154b143b140b16351b25184b064b061b0b68021303210 box19941_20_gram94_run0_eq (box19941_20_gram94_run32_eq)

def box19941_20_gram94 : Tree 12 := .close 44 0xb680b6408694b05450626052653264b160b1b6a1635161b0b680321061b4869421536052653264b1b6a16351534184b061b0b680a1b461b48694b65260526532a6b154b143b140b16351b25184b064b061b0b68021303210
private theorem box19941_20_gram94_checked : box19941_20_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram93_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram94_run (by decide +kernel)

private def box19941_20_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram93_right.bind (run row19941Orientation.signs 4 0x71baa1b4b7a474b1))).map Grid.toRows)
private def box19941_20_gram95_run0 : Option (Grid 12) := box19941_20_gram95_run0Rows.map Grid.ofRows
private theorem box19941_20_gram95_run0_eq : (box19941_20_gram93_right.bind (run row19941Orientation.signs 4 0x71baa1b4b7a474b1)) = box19941_20_gram95_run0 := by decide +kernel

private theorem box19941_20_gram95_run : box19941_20_gram93_right.bind (run row19941Orientation.signs 4 0x71baa1b4b7a474b1) = box19941_20_gram95_run0 :=
  box19941_20_gram95_run0_eq

def box19941_20_gram95 : Tree 12 := .close 4 0x71baa1b4b7a474b1
private theorem box19941_20_gram95_checked : box19941_20_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram93_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram95_run (by decide +kernel)

def box19941_20_gram93 : Tree 12 := .split 56 0x86942153b652605265326351b25164b061b0b6802130321086942153b652605265326351b25164b061b0b6802130321086942153b652b25164b0213032102153b65260526532b671b25161b0632060526532b67184b06320612053104310605250b140b1b031b073705174ba71bab731 4 11 (58767201607448) box19941_20_gram94 box19941_20_gram95
private theorem box19941_20_gram93_checked : box19941_20_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram92_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram93_run box19941_20_gram93_left_eq box19941_20_gram93_right_eq box19941_20_gram94_checked box19941_20_gram95_checked

private def box19941_20_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram92_right.bind (run row19941Orientation.signs 9 0x536265323210215353b12150531050b1b031))).map Grid.toRows)
private def box19941_20_gram96_run0 : Option (Grid 12) := box19941_20_gram96_run0Rows.map Grid.ofRows
private theorem box19941_20_gram96_run0_eq : (box19941_20_gram92_right.bind (run row19941Orientation.signs 9 0x536265323210215353b12150531050b1b031)) = box19941_20_gram96_run0 := by decide +kernel

private theorem box19941_20_gram96_run : box19941_20_gram92_right.bind (run row19941Orientation.signs 9 0x536265323210215353b12150531050b1b031) = box19941_20_gram96_run0 :=
  box19941_20_gram96_run0_eq

def box19941_20_gram96 : Tree 12 := .close 9 0x536265323210215353b12150531050b1b031
private theorem box19941_20_gram96_checked : box19941_20_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram92_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram96_run (by decide +kernel)

def box19941_20_gram92 : Tree 12 := .split 7 0xb073705175baa5b1a1b4b051b731 3 11 (-127490167093845) box19941_20_gram93 box19941_20_gram96
private theorem box19941_20_gram92_checked : box19941_20_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram91_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram92_run box19941_20_gram92_left_eq box19941_20_gram92_right_eq box19941_20_gram93_checked box19941_20_gram96_checked

private def box19941_20_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram91_right.bind (run row19941Orientation.signs 19 0x65326320605250b1b6716571b07370b1b073a051705175baa5b171baa1b4b652b251b051b731))).map Grid.toRows)
private def box19941_20_gram97_run0 : Option (Grid 12) := box19941_20_gram97_run0Rows.map Grid.ofRows
private theorem box19941_20_gram97_run0_eq : (box19941_20_gram91_right.bind (run row19941Orientation.signs 19 0x65326320605250b1b6716571b07370b1b073a051705175baa5b171baa1b4b652b251b051b731)) = box19941_20_gram97_run0 := by decide +kernel

private theorem box19941_20_gram97_run : box19941_20_gram91_right.bind (run row19941Orientation.signs 19 0x65326320605250b1b6716571b07370b1b073a051705175baa5b171baa1b4b652b251b051b731) = box19941_20_gram97_run0 :=
  box19941_20_gram97_run0_eq

private def box19941_20_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram97_run0 0 0 3 11 (-127490167093845) false).map Grid.toRows)
private def box19941_20_gram97_left : Option (Grid 12) := box19941_20_gram97_leftRows.map Grid.ofRows
private theorem box19941_20_gram97_left_eq : splitChild? row19941Orientation.signs box19941_20_gram97_run0 0 0 3 11 (-127490167093845) false = box19941_20_gram97_left := by decide +kernel

private def box19941_20_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram97_run0 0 0 3 11 (-127490167093845) true).map Grid.toRows)
private def box19941_20_gram97_right : Option (Grid 12) := box19941_20_gram97_rightRows.map Grid.ofRows
private theorem box19941_20_gram97_right_eq : splitChild? row19941Orientation.signs box19941_20_gram97_run0 0 0 3 11 (-127490167093845) true = box19941_20_gram97_right := by decide +kernel

private def box19941_20_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram97_left.bind (run row19941Orientation.signs 6 0x605250b171ba81b3b073b731))).map Grid.toRows)
private def box19941_20_gram98_run0 : Option (Grid 12) := box19941_20_gram98_run0Rows.map Grid.ofRows
private theorem box19941_20_gram98_run0_eq : (box19941_20_gram97_left.bind (run row19941Orientation.signs 6 0x605250b171ba81b3b073b731)) = box19941_20_gram98_run0 := by decide +kernel

private theorem box19941_20_gram98_run : box19941_20_gram97_left.bind (run row19941Orientation.signs 6 0x605250b171ba81b3b073b731) = box19941_20_gram98_run0 :=
  box19941_20_gram98_run0_eq

private def box19941_20_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram98_run0 0 0 4 11 (58767201607448) false).map Grid.toRows)
private def box19941_20_gram98_left : Option (Grid 12) := box19941_20_gram98_leftRows.map Grid.ofRows
private theorem box19941_20_gram98_left_eq : splitChild? row19941Orientation.signs box19941_20_gram98_run0 0 0 4 11 (58767201607448) false = box19941_20_gram98_left := by decide +kernel

private def box19941_20_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram98_run0 0 0 4 11 (58767201607448) true).map Grid.toRows)
private def box19941_20_gram98_right : Option (Grid 12) := box19941_20_gram98_rightRows.map Grid.ofRows
private theorem box19941_20_gram98_right_eq : splitChild? row19941Orientation.signs box19941_20_gram98_run0 0 0 4 11 (58767201607448) true = box19941_20_gram98_right := by decide +kernel

private def box19941_20_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram98_left.bind (run row19941Orientation.signs 14 0xb6a7a6b1612061b460b464b1b671612060b4b671703171baa1b440b1))).map Grid.toRows)
private def box19941_20_gram99_run0 : Option (Grid 12) := box19941_20_gram99_run0Rows.map Grid.ofRows
private theorem box19941_20_gram99_run0_eq : (box19941_20_gram98_left.bind (run row19941Orientation.signs 14 0xb6a7a6b1612061b460b464b1b671612060b4b671703171baa1b440b1)) = box19941_20_gram99_run0 := by decide +kernel

private theorem box19941_20_gram99_run : box19941_20_gram98_left.bind (run row19941Orientation.signs 14 0xb6a7a6b1612061b460b464b1b671612060b4b671703171baa1b440b1) = box19941_20_gram99_run0 :=
  box19941_20_gram99_run0_eq

private def box19941_20_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram99_run0 0 0 1 11 (64494115397981) false).map Grid.toRows)
private def box19941_20_gram99_left : Option (Grid 12) := box19941_20_gram99_leftRows.map Grid.ofRows
private theorem box19941_20_gram99_left_eq : splitChild? row19941Orientation.signs box19941_20_gram99_run0 0 0 1 11 (64494115397981) false = box19941_20_gram99_left := by decide +kernel

private def box19941_20_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram99_run0 0 0 1 11 (64494115397981) true).map Grid.toRows)
private def box19941_20_gram99_right : Option (Grid 12) := box19941_20_gram99_rightRows.map Grid.ofRows
private theorem box19941_20_gram99_right_eq : splitChild? row19941Orientation.signs box19941_20_gram99_run0 0 0 1 11 (64494115397981) true = box19941_20_gram99_right := by decide +kernel

private def box19941_20_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram99_left.bind (run row19941Orientation.signs 32 0x8094906292719761726184b061b0b63061b49764b654b054506264b1b6a161b460b49184b6546152653264b184b063706120b6a760b480736052a6b150b140b1b671703174ba71baa1b461b487b3b07374b154b1))).map Grid.toRows)
private def box19941_20_gram100_run0 : Option (Grid 12) := box19941_20_gram100_run0Rows.map Grid.ofRows
private theorem box19941_20_gram100_run0_eq : (box19941_20_gram99_left.bind (run row19941Orientation.signs 32 0x8094906292719761726184b061b0b63061b49764b654b054506264b1b6a161b460b49184b6546152653264b184b063706120b6a760b480736052a6b150b140b1b671703174ba71baa1b461b487b3b07374b154b1)) = box19941_20_gram100_run0 := by decide +kernel

private def box19941_20_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram100_run0.bind (run row19941Orientation.signs 10 0x8094906292719761726184b061b0b63061b49764))).map Grid.toRows)
private def box19941_20_gram100_run32 : Option (Grid 12) := box19941_20_gram100_run32Rows.map Grid.ofRows
private theorem box19941_20_gram100_run32_eq : (box19941_20_gram100_run0.bind (run row19941Orientation.signs 10 0x8094906292719761726184b061b0b63061b49764)) = box19941_20_gram100_run32 := by decide +kernel

private theorem box19941_20_gram100_run : box19941_20_gram99_left.bind (run row19941Orientation.signs 42 0x8094906292719761726184b061b0b63061b49764b654b054506264b1b6a161b460b49184b6546152653264b184b063706120b6a760b480736052a6b150b140b1b671703174ba71baa1b461b487b3b07374b154b1) = box19941_20_gram100_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x8094906292719761726184b061b0b63061b49764b654b054506264b1b6a161b460b49184b6546152653264b184b063706120b6a760b480736052a6b150b140b1b671703174ba71baa1b461b487b3b07374b154b1 box19941_20_gram100_run0_eq (box19941_20_gram100_run32_eq)

def box19941_20_gram100 : Tree 12 := .close 42 0x8094906292719761726184b061b0b63061b49764b654b054506264b1b6a161b460b49184b6546152653264b184b063706120b6a760b480736052a6b150b140b1b671703174ba71baa1b461b487b3b07374b154b1
private theorem box19941_20_gram100_checked : box19941_20_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram99_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram100_run (by decide +kernel)

private def box19941_20_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram99_right.bind (run row19941Orientation.signs 32 0x809490629271976172616130637561b460b491849764b6546052653275b164b150b140b1b67184b06370612074ba71bab6a761b460b481b3b0736052a6b174b164b154b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_20_gram101_run0 : Option (Grid 12) := box19941_20_gram101_run0Rows.map Grid.ofRows
private theorem box19941_20_gram101_run0_eq : (box19941_20_gram99_right.bind (run row19941Orientation.signs 32 0x809490629271976172616130637561b460b491849764b6546052653275b164b150b140b1b67184b06370612074ba71bab6a761b460b481b3b0736052a6b174b164b154b150b140b1b671b731b031)) = box19941_20_gram101_run0 := by decide +kernel

private def box19941_20_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram101_run0.bind (run row19941Orientation.signs 7 0x8094906292719761726161306375))).map Grid.toRows)
private def box19941_20_gram101_run32 : Option (Grid 12) := box19941_20_gram101_run32Rows.map Grid.ofRows
private theorem box19941_20_gram101_run32_eq : (box19941_20_gram101_run0.bind (run row19941Orientation.signs 7 0x8094906292719761726161306375)) = box19941_20_gram101_run32 := by decide +kernel

private theorem box19941_20_gram101_run : box19941_20_gram99_right.bind (run row19941Orientation.signs 39 0x809490629271976172616130637561b460b491849764b6546052653275b164b150b140b1b67184b06370612074ba71bab6a761b460b481b3b0736052a6b174b164b154b150b140b1b671b731b031) = box19941_20_gram101_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x809490629271976172616130637561b460b491849764b6546052653275b164b150b140b1b67184b06370612074ba71bab6a761b460b481b3b0736052a6b174b164b154b150b140b1b671b731b031 box19941_20_gram101_run0_eq (box19941_20_gram101_run32_eq)

def box19941_20_gram101 : Tree 12 := .close 39 0x809490629271976172616130637561b460b491849764b6546052653275b164b150b140b1b67184b06370612074ba71bab6a761b460b481b3b0736052a6b174b164b154b150b140b1b671b731b031
private theorem box19941_20_gram101_checked : box19941_20_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram99_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram101_run (by decide +kernel)

def box19941_20_gram99 : Tree 12 := .split 14 0xb6a7a6b1612061b460b464b1b671612060b4b671703171baa1b440b1 1 11 (64494115397981) box19941_20_gram100 box19941_20_gram101
private theorem box19941_20_gram99_checked : box19941_20_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram98_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram99_run box19941_20_gram99_left_eq box19941_20_gram99_right_eq box19941_20_gram100_checked box19941_20_gram101_checked

private def box19941_20_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram98_right.bind (run row19941Orientation.signs 5 0xba71b73171bab1a7a1b4))).map Grid.toRows)
private def box19941_20_gram102_run0 : Option (Grid 12) := box19941_20_gram102_run0Rows.map Grid.ofRows
private theorem box19941_20_gram102_run0_eq : (box19941_20_gram98_right.bind (run row19941Orientation.signs 5 0xba71b73171bab1a7a1b4)) = box19941_20_gram102_run0 := by decide +kernel

private theorem box19941_20_gram102_run : box19941_20_gram98_right.bind (run row19941Orientation.signs 5 0xba71b73171bab1a7a1b4) = box19941_20_gram102_run0 :=
  box19941_20_gram102_run0_eq

def box19941_20_gram102 : Tree 12 := .close 5 0xba71b73171bab1a7a1b4
private theorem box19941_20_gram102_checked : box19941_20_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram98_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram102_run (by decide +kernel)

def box19941_20_gram98 : Tree 12 := .split 6 0x605250b171ba81b3b073b731 4 11 (58767201607448) box19941_20_gram99 box19941_20_gram102
private theorem box19941_20_gram98_checked : box19941_20_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram97_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram98_run box19941_20_gram98_left_eq box19941_20_gram98_right_eq box19941_20_gram99_checked box19941_20_gram102_checked

private def box19941_20_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram97_right.bind (run row19941Orientation.signs 25 0xb460b63060b4b6a161b0b680a68061b4869460526532b671a8b084b064b061b0b7306320a0b480b3605250b140b1b031b073))).map Grid.toRows)
private def box19941_20_gram103_run0 : Option (Grid 12) := box19941_20_gram103_run0Rows.map Grid.ofRows
private theorem box19941_20_gram103_run0_eq : (box19941_20_gram97_right.bind (run row19941Orientation.signs 25 0xb460b63060b4b6a161b0b680a68061b4869460526532b671a8b084b064b061b0b7306320a0b480b3605250b140b1b031b073)) = box19941_20_gram103_run0 := by decide +kernel

private theorem box19941_20_gram103_run : box19941_20_gram97_right.bind (run row19941Orientation.signs 25 0xb460b63060b4b6a161b0b680a68061b4869460526532b671a8b084b064b061b0b7306320a0b480b3605250b140b1b031b073) = box19941_20_gram103_run0 :=
  box19941_20_gram103_run0_eq

def box19941_20_gram103 : Tree 12 := .close 25 0xb460b63060b4b6a161b0b680a68061b4869460526532b671a8b084b064b061b0b7306320a0b480b3605250b140b1b031b073
private theorem box19941_20_gram103_checked : box19941_20_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram97_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram103_run (by decide +kernel)

def box19941_20_gram97 : Tree 12 := .split 19 0x65326320605250b1b6716571b07370b1b073a051705175baa5b171baa1b4b652b251b051b731 3 11 (-127490167093845) box19941_20_gram98 box19941_20_gram103
private theorem box19941_20_gram97_checked : box19941_20_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram91_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram97_run box19941_20_gram97_left_eq box19941_20_gram97_right_eq box19941_20_gram98_checked box19941_20_gram103_checked

def box19941_20_gram91 : Tree 12 := .split 0 0x0 1 11 (58767201607448) box19941_20_gram92 box19941_20_gram97
theorem box19941_20_gram91_checked : box19941_20_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram77_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram91_run box19941_20_gram91_left_eq box19941_20_gram91_right_eq box19941_20_gram92_checked box19941_20_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
