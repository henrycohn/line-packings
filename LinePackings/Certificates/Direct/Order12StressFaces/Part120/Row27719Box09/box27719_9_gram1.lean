module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box09.Bounds

/-! # Gram checks for row 27719 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_9_gram1_run : box27719_9_gram0_left.bind (run row27719Orientation.signs 0 0x0) = box27719_9_gram0_left :=
  run_from_zero row27719Orientation.signs 0 box27719_9_gram0_left

private def box27719_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram0_left 0 0 1 6 (117528569079968) false).map Grid.toRows)
private def box27719_9_gram1_left : Option (Grid 12) := box27719_9_gram1_leftRows.map Grid.ofRows
private theorem box27719_9_gram1_left_eq : splitChild? row27719Orientation.signs box27719_9_gram0_left 0 0 1 6 (117528569079968) false = box27719_9_gram1_left := by decide +kernel

private def box27719_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram0_left 0 0 1 6 (117528569079968) true).map Grid.toRows)
private def box27719_9_gram1_right : Option (Grid 12) := box27719_9_gram1_rightRows.map Grid.ofRows
private theorem box27719_9_gram1_right_eq : splitChild? row27719Orientation.signs box27719_9_gram0_left 0 0 1 6 (117528569079968) true = box27719_9_gram1_right := by decide +kernel

private def box27719_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram1_left.bind (run row27719Orientation.signs 6 0xa38660836310608380616310))).map Grid.toRows)
private def box27719_9_gram2_run0 : Option (Grid 12) := box27719_9_gram2_run0Rows.map Grid.ofRows
private theorem box27719_9_gram2_run0_eq : (box27719_9_gram1_left.bind (run row27719Orientation.signs 6 0xa38660836310608380616310)) = box27719_9_gram2_run0 := by decide +kernel

private theorem box27719_9_gram2_run : box27719_9_gram1_left.bind (run row27719Orientation.signs 6 0xa38660836310608380616310) = box27719_9_gram2_run0 :=
  box27719_9_gram2_run0_eq

private def box27719_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram2_run0 0 0 1 6 (72551732516032) false).map Grid.toRows)
private def box27719_9_gram2_left : Option (Grid 12) := box27719_9_gram2_leftRows.map Grid.ofRows
private theorem box27719_9_gram2_left_eq : splitChild? row27719Orientation.signs box27719_9_gram2_run0 0 0 1 6 (72551732516032) false = box27719_9_gram2_left := by decide +kernel

private def box27719_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram2_run0 0 0 1 6 (72551732516032) true).map Grid.toRows)
private def box27719_9_gram2_right : Option (Grid 12) := box27719_9_gram2_rightRows.map Grid.ofRows
private theorem box27719_9_gram2_right_eq : splitChild? row27719Orientation.signs box27719_9_gram2_run0 0 0 1 6 (72551732516032) true = box27719_9_gram2_right := by decide +kernel

private def box27719_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram2_left.bind (run row27719Orientation.signs 13 0x613063b9b3a8b3a6a386b3a5ba6596a3a9836083a653ba616310))).map Grid.toRows)
private def box27719_9_gram3_run0 : Option (Grid 12) := box27719_9_gram3_run0Rows.map Grid.ofRows
private theorem box27719_9_gram3_run0_eq : (box27719_9_gram2_left.bind (run row27719Orientation.signs 13 0x613063b9b3a8b3a6a386b3a5ba6596a3a9836083a653ba616310)) = box27719_9_gram3_run0 := by decide +kernel

private theorem box27719_9_gram3_run : box27719_9_gram2_left.bind (run row27719Orientation.signs 13 0x613063b9b3a8b3a6a386b3a5ba6596a3a9836083a653ba616310) = box27719_9_gram3_run0 :=
  box27719_9_gram3_run0_eq

def box27719_9_gram3 : Tree 12 := .close 13 0x613063b9b3a8b3a6a386b3a5ba6596a3a9836083a653ba616310
private theorem box27719_9_gram3_checked : box27719_9_gram3.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27719_9_gram3_run (by decide +kernel)

private def box27719_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram2_right.bind (run row27719Orientation.signs 18 0x106363b9b365965363b9b3a8b3a5ba6596a3a983a653ba616310a386a1866083a6536310))).map Grid.toRows)
private def box27719_9_gram4_run0 : Option (Grid 12) := box27719_9_gram4_run0Rows.map Grid.ofRows
private theorem box27719_9_gram4_run0_eq : (box27719_9_gram2_right.bind (run row27719Orientation.signs 18 0x106363b9b365965363b9b3a8b3a5ba6596a3a983a653ba616310a386a1866083a6536310)) = box27719_9_gram4_run0 := by decide +kernel

private theorem box27719_9_gram4_run : box27719_9_gram2_right.bind (run row27719Orientation.signs 18 0x106363b9b365965363b9b3a8b3a5ba6596a3a983a653ba616310a386a1866083a6536310) = box27719_9_gram4_run0 :=
  box27719_9_gram4_run0_eq

def box27719_9_gram4 : Tree 12 := .close 18 0x106363b9b365965363b9b3a8b3a5ba6596a3a983a653ba616310a386a1866083a6536310
private theorem box27719_9_gram4_checked : box27719_9_gram4.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box27719_9_gram4_run (by decide +kernel)

def box27719_9_gram2 : Tree 12 := .split 6 0xa38660836310608380616310 1 6 (72551732516032) box27719_9_gram3 box27719_9_gram4
private theorem box27719_9_gram2_checked : box27719_9_gram2.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27719_9_gram2_run box27719_9_gram2_left_eq box27719_9_gram2_right_eq box27719_9_gram3_checked box27719_9_gram4_checked

private def box27719_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram1_right.bind (run row27719Orientation.signs 32 0x64b1216021303210b16560212160213061203210602121606021213061203210216021303210602121602130612032106021216021306120321064b96021216096502130b210321084b9b06550616021b4902160213061203210b06550616021213061203210213032102160))).map Grid.toRows)
private def box27719_9_gram5_run0 : Option (Grid 12) := box27719_9_gram5_run0Rows.map Grid.ofRows
private theorem box27719_9_gram5_run0_eq : (box27719_9_gram1_right.bind (run row27719Orientation.signs 32 0x64b1216021303210b16560212160213061203210602121606021213061203210216021303210602121602130612032106021216021306120321064b96021216096502130b210321084b9b06550616021b4902160213061203210b06550616021213061203210213032102160)) = box27719_9_gram5_run0 := by decide +kernel

private def box27719_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram5_run0.bind (run row27719Orientation.signs 22 0x64b1216021303210b16560212160213061203210602121606021213061203210216021303210602121602130))).map Grid.toRows)
private def box27719_9_gram5_run32 : Option (Grid 12) := box27719_9_gram5_run32Rows.map Grid.ofRows
private theorem box27719_9_gram5_run32_eq : (box27719_9_gram5_run0.bind (run row27719Orientation.signs 22 0x64b1216021303210b16560212160213061203210602121606021213061203210216021303210602121602130)) = box27719_9_gram5_run32 := by decide +kernel

private theorem box27719_9_gram5_run : box27719_9_gram1_right.bind (run row27719Orientation.signs 54 0x64b1216021303210b16560212160213061203210602121606021213061203210216021303210602121602130612032106021216021306120321064b96021216096502130b210321084b9b06550616021b4902160213061203210b06550616021213061203210213032102160) = box27719_9_gram5_run32 :=
  run_from_eq row27719Orientation.signs 32 22 0x64b1216021303210b16560212160213061203210602121606021213061203210216021303210602121602130612032106021216021306120321064b96021216096502130b210321084b9b06550616021b4902160213061203210b06550616021213061203210213032102160 box27719_9_gram5_run0_eq (box27719_9_gram5_run32_eq)

private def box27719_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram5_run32 0 0 0 6 (82418097462917) false).map Grid.toRows)
private def box27719_9_gram5_left : Option (Grid 12) := box27719_9_gram5_leftRows.map Grid.ofRows
private theorem box27719_9_gram5_left_eq : splitChild? row27719Orientation.signs box27719_9_gram5_run32 0 0 0 6 (82418097462917) false = box27719_9_gram5_left := by decide +kernel

private def box27719_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram5_run32 0 0 0 6 (82418097462917) true).map Grid.toRows)
private def box27719_9_gram5_right : Option (Grid 12) := box27719_9_gram5_rightRows.map Grid.ofRows
private theorem box27719_9_gram5_right_eq : splitChild? row27719Orientation.signs box27719_9_gram5_run32 0 0 0 6 (82418097462917) true = box27719_9_gram5_right := by decide +kernel

private def box27719_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram5_left.bind (run row27719Orientation.signs 6 0xb64164b0b490b46061206410))).map Grid.toRows)
private def box27719_9_gram6_run0 : Option (Grid 12) := box27719_9_gram6_run0Rows.map Grid.ofRows
private theorem box27719_9_gram6_run0_eq : (box27719_9_gram5_left.bind (run row27719Orientation.signs 6 0xb64164b0b490b46061206410)) = box27719_9_gram6_run0 := by decide +kernel

private theorem box27719_9_gram6_run : box27719_9_gram5_left.bind (run row27719Orientation.signs 6 0xb64164b0b490b46061206410) = box27719_9_gram6_run0 :=
  box27719_9_gram6_run0_eq

def box27719_9_gram6 : Tree 12 := .close 6 0xb64164b0b490b46061206410
private theorem box27719_9_gram6_checked : box27719_9_gram6.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box27719_9_gram6_run (by decide +kernel)

private def box27719_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram5_right.bind (run row27719Orientation.signs 32 0xa08686a4a684a0648064a053a47264b15341504142314031b4908460546086402130642061204310321043b942a784a6a486a274b064a463a263a47264b154b140b1b041504142314031b321b4908460b24021306420632061204310321043b942a784a6a486a386b165b065a274a263a653a47284b164b154b140b1b2615061b04142314031b321b49021306320612064104310321043b942a7a486a386b165b065a263a653a25384b164b140b1b2615061b0414031b3215321b49021306320612064104310321043b9a386b165b0655263a65340b1b26152615061b32143502130632061203210b165b06554b1b261506121602130612063103210))).map Grid.toRows)
private def box27719_9_gram7_run0 : Option (Grid 12) := box27719_9_gram7_run0Rows.map Grid.ofRows
private theorem box27719_9_gram7_run0_eq : (box27719_9_gram5_right.bind (run row27719Orientation.signs 32 0xa08686a4a684a0648064a053a47264b15341504142314031b4908460546086402130642061204310321043b942a784a6a486a274b064a463a263a47264b154b140b1b041504142314031b321b4908460b24021306420632061204310321043b942a784a6a486a386b165b065a274a263a653a47284b164b154b140b1b2615061b04142314031b321b49021306320612064104310321043b942a7a486a386b165b065a263a653a25384b164b140b1b2615061b0414031b3215321b49021306320612064104310321043b9a386b165b0655263a65340b1b26152615061b32143502130632061203210b165b06554b1b261506121602130612063103210)) = box27719_9_gram7_run0 := by decide +kernel

private def box27719_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram7_run0.bind (run row27719Orientation.signs 32 0xa08686a4a684a0648064a053a47264b15341504142314031b4908460546086402130642061204310321043b942a784a6a486a274b064a463a263a47264b154b140b1b041504142314031b321b4908460b24021306420632061204310321043b942a784a6a486a386b165b065a274a263a653a47284b164b154b140b1b2615061b04142314031b321b49021306320612064104310321043b942a7a486a386b165b065a263a653a25384b164b140b1b2615061b0414031b3215321b490))).map Grid.toRows)
private def box27719_9_gram7_run32 : Option (Grid 12) := box27719_9_gram7_run32Rows.map Grid.ofRows
private theorem box27719_9_gram7_run32_eq : (box27719_9_gram7_run0.bind (run row27719Orientation.signs 32 0xa08686a4a684a0648064a053a47264b15341504142314031b4908460546086402130642061204310321043b942a784a6a486a274b064a463a263a47264b154b140b1b041504142314031b321b4908460b24021306420632061204310321043b942a784a6a486a386b165b065a274a263a653a47284b164b154b140b1b2615061b04142314031b321b49021306320612064104310321043b942a7a486a386b165b065a263a653a25384b164b140b1b2615061b0414031b3215321b490)) = box27719_9_gram7_run32 := by decide +kernel

private def box27719_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram7_run32.bind (run row27719Orientation.signs 32 0xa08686a4a684a0648064a053a47264b15341504142314031b4908460546086402130642061204310321043b942a784a6a486a274b064a463a263a47264b154b140b1b041504142314031b321b4908460b24021306420632061204310321043b942a784a6a486a386b165b065a274a263a653a47284b164b154b140b1))).map Grid.toRows)
private def box27719_9_gram7_run64 : Option (Grid 12) := box27719_9_gram7_run64Rows.map Grid.ofRows
private theorem box27719_9_gram7_run64_eq : (box27719_9_gram7_run32.bind (run row27719Orientation.signs 32 0xa08686a4a684a0648064a053a47264b15341504142314031b4908460546086402130642061204310321043b942a784a6a486a274b064a463a263a47264b154b140b1b041504142314031b321b4908460b24021306420632061204310321043b942a784a6a486a386b165b065a274a263a653a47284b164b154b140b1)) = box27719_9_gram7_run64 := by decide +kernel

private def box27719_9_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram7_run64.bind (run row27719Orientation.signs 30 0xa08686a4a684a0648064a053a47264b15341504142314031b4908460546086402130642061204310321043b942a784a6a486a274b064a463a263a472))).map Grid.toRows)
private def box27719_9_gram7_run96 : Option (Grid 12) := box27719_9_gram7_run96Rows.map Grid.ofRows
private theorem box27719_9_gram7_run96_eq : (box27719_9_gram7_run64.bind (run row27719Orientation.signs 30 0xa08686a4a684a0648064a053a47264b15341504142314031b4908460546086402130642061204310321043b942a784a6a486a274b064a463a263a472)) = box27719_9_gram7_run96 := by decide +kernel

private theorem box27719_9_gram7_run : box27719_9_gram5_right.bind (run row27719Orientation.signs 126 0xa08686a4a684a0648064a053a47264b15341504142314031b4908460546086402130642061204310321043b942a784a6a486a274b064a463a263a47264b154b140b1b041504142314031b321b4908460b24021306420632061204310321043b942a784a6a486a386b165b065a274a263a653a47284b164b154b140b1b2615061b04142314031b321b49021306320612064104310321043b942a7a486a386b165b065a263a653a25384b164b140b1b2615061b0414031b3215321b49021306320612064104310321043b9a386b165b0655263a65340b1b26152615061b32143502130632061203210b165b06554b1b261506121602130612063103210) = box27719_9_gram7_run96 :=
  run_from_eq row27719Orientation.signs 32 94 0xa08686a4a684a0648064a053a47264b15341504142314031b4908460546086402130642061204310321043b942a784a6a486a274b064a463a263a47264b154b140b1b041504142314031b321b4908460b24021306420632061204310321043b942a784a6a486a386b165b065a274a263a653a47284b164b154b140b1b2615061b04142314031b321b49021306320612064104310321043b942a7a486a386b165b065a263a653a25384b164b140b1b2615061b0414031b3215321b49021306320612064104310321043b9a386b165b0655263a65340b1b26152615061b32143502130632061203210b165b06554b1b261506121602130612063103210 box27719_9_gram7_run0_eq (run_from_eq row27719Orientation.signs 32 62 0xa08686a4a684a0648064a053a47264b15341504142314031b4908460546086402130642061204310321043b942a784a6a486a274b064a463a263a47264b154b140b1b041504142314031b321b4908460b24021306420632061204310321043b942a784a6a486a386b165b065a274a263a653a47284b164b154b140b1b2615061b04142314031b321b49021306320612064104310321043b942a7a486a386b165b065a263a653a25384b164b140b1b2615061b0414031b3215321b490 box27719_9_gram7_run32_eq (run_from_eq row27719Orientation.signs 32 30 0xa08686a4a684a0648064a053a47264b15341504142314031b4908460546086402130642061204310321043b942a784a6a486a274b064a463a263a47264b154b140b1b041504142314031b321b4908460b24021306420632061204310321043b942a784a6a486a386b165b065a274a263a653a47284b164b154b140b1 box27719_9_gram7_run64_eq (box27719_9_gram7_run96_eq)))

def box27719_9_gram7 : Tree 12 := .close 126 0xa08686a4a684a0648064a053a47264b15341504142314031b4908460546086402130642061204310321043b942a784a6a486a274b064a463a263a47264b154b140b1b041504142314031b321b4908460b24021306420632061204310321043b942a784a6a486a386b165b065a274a263a653a47284b164b154b140b1b2615061b04142314031b321b49021306320612064104310321043b942a7a486a386b165b065a263a653a25384b164b140b1b2615061b0414031b3215321b49021306320612064104310321043b9a386b165b0655263a65340b1b26152615061b32143502130632061203210b165b06554b1b261506121602130612063103210
private theorem box27719_9_gram7_checked : box27719_9_gram7.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box27719_9_gram7_run (by decide +kernel)

def box27719_9_gram5 : Tree 12 := .split 54 0x64b1216021303210b16560212160213061203210602121606021213061203210216021303210602121602130612032106021216021306120321064b96021216096502130b210321084b9b06550616021b4902160213061203210b06550616021213061203210213032102160 0 6 (82418097462917) box27719_9_gram6 box27719_9_gram7
private theorem box27719_9_gram5_checked : box27719_9_gram5.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27719_9_gram5_run box27719_9_gram5_left_eq box27719_9_gram5_right_eq box27719_9_gram6_checked box27719_9_gram7_checked

def box27719_9_gram1 : Tree 12 := .split 0 0x0 1 6 (117528569079968) box27719_9_gram2 box27719_9_gram5
theorem box27719_9_gram1_checked : box27719_9_gram1.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27719_9_gram1_run box27719_9_gram1_left_eq box27719_9_gram1_right_eq box27719_9_gram2_checked box27719_9_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
