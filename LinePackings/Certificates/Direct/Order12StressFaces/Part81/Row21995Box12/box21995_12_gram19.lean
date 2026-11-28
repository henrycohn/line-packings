module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

/-! # Gram checks for row 21995 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram13_right.bind (run row21995Orientation.signs 1 0xb310))).map Grid.toRows)
private def box21995_12_gram19_run0 : Option (Grid 12) := box21995_12_gram19_run0Rows.map Grid.ofRows
private theorem box21995_12_gram19_run0_eq : (box21995_12_gram13_right.bind (run row21995Orientation.signs 1 0xb310)) = box21995_12_gram19_run0 := by decide +kernel

private theorem box21995_12_gram19_run : box21995_12_gram13_right.bind (run row21995Orientation.signs 1 0xb310) = box21995_12_gram19_run0 :=
  box21995_12_gram19_run0_eq

private def box21995_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram19_run0 0 0 0 5 (176368198323610) false).map Grid.toRows)
private def box21995_12_gram19_left : Option (Grid 12) := box21995_12_gram19_leftRows.map Grid.ofRows
private theorem box21995_12_gram19_left_eq : splitChild? row21995Orientation.signs box21995_12_gram19_run0 0 0 0 5 (176368198323610) false = box21995_12_gram19_left := by decide +kernel

private def box21995_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram19_run0 0 0 0 5 (176368198323610) true).map Grid.toRows)
private def box21995_12_gram19_right : Option (Grid 12) := box21995_12_gram19_rightRows.map Grid.ofRows
private theorem box21995_12_gram19_right_eq : splitChild? row21995Orientation.signs box21995_12_gram19_run0 0 0 0 5 (176368198323610) true = box21995_12_gram19_right := by decide +kernel

private def box21995_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram19_left.bind (run row21995Orientation.signs 32 0x54b14051b4a054b1a0b1a0514051b4a0a1b5a532a5b154b1a2b1a0b1b251a0514051b4a021303210a1b5a53254b1a0514051b4a0a3b2a5b154b1a0b1b251a051b4a021303210a1b5a532a5b1a2b1b251a051405121303210a1b58253a3b2a0b2a532a5b154b1a2b1b251542121303210a1b8a8b7a1b5a3b2a532b781b251b690b46021307120321071537053a3b2a2b1b351b251b05121505310))).map Grid.toRows)
private def box21995_12_gram20_run0 : Option (Grid 12) := box21995_12_gram20_run0Rows.map Grid.ofRows
private theorem box21995_12_gram20_run0_eq : (box21995_12_gram19_left.bind (run row21995Orientation.signs 32 0x54b14051b4a054b1a0b1a0514051b4a0a1b5a532a5b154b1a2b1a0b1b251a0514051b4a021303210a1b5a53254b1a0514051b4a0a3b2a5b154b1a0b1b251a051b4a021303210a1b5a532a5b1a2b1b251a051405121303210a1b58253a3b2a0b2a532a5b154b1a2b1b251542121303210a1b8a8b7a1b5a3b2a532b781b251b690b46021307120321071537053a3b2a2b1b351b251b05121505310)) = box21995_12_gram20_run0 := by decide +kernel

private def box21995_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram20_run0.bind (run row21995Orientation.signs 32 0x54b14051b4a054b1a0b1a0514051b4a0a1b5a532a5b154b1a2b1a0b1b251a0514051b4a021303210a1b5a53254b1a0514051b4a0a3b2a5b154b1a0b1b251a051b4a021303210a1b5a532a5b1a2b1b251a051405121303210a1b5))).map Grid.toRows)
private def box21995_12_gram20_run32 : Option (Grid 12) := box21995_12_gram20_run32Rows.map Grid.ofRows
private theorem box21995_12_gram20_run32_eq : (box21995_12_gram20_run0.bind (run row21995Orientation.signs 32 0x54b14051b4a054b1a0b1a0514051b4a0a1b5a532a5b154b1a2b1a0b1b251a0514051b4a021303210a1b5a53254b1a0514051b4a0a3b2a5b154b1a0b1b251a051b4a021303210a1b5a532a5b1a2b1b251a051405121303210a1b5)) = box21995_12_gram20_run32 := by decide +kernel

private def box21995_12_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram20_run32.bind (run row21995Orientation.signs 13 0x54b14051b4a054b1a0b1a0514051b4a0a1b5a532a5b154b1a2b1))).map Grid.toRows)
private def box21995_12_gram20_run64 : Option (Grid 12) := box21995_12_gram20_run64Rows.map Grid.ofRows
private theorem box21995_12_gram20_run64_eq : (box21995_12_gram20_run32.bind (run row21995Orientation.signs 13 0x54b14051b4a054b1a0b1a0514051b4a0a1b5a532a5b154b1a2b1)) = box21995_12_gram20_run64 := by decide +kernel

private theorem box21995_12_gram20_run : box21995_12_gram19_left.bind (run row21995Orientation.signs 77 0x54b14051b4a054b1a0b1a0514051b4a0a1b5a532a5b154b1a2b1a0b1b251a0514051b4a021303210a1b5a53254b1a0514051b4a0a3b2a5b154b1a0b1b251a051b4a021303210a1b5a532a5b1a2b1b251a051405121303210a1b58253a3b2a0b2a532a5b154b1a2b1b251542121303210a1b8a8b7a1b5a3b2a532b781b251b690b46021307120321071537053a3b2a2b1b351b251b05121505310) = box21995_12_gram20_run64 :=
  run_from_eq row21995Orientation.signs 32 45 0x54b14051b4a054b1a0b1a0514051b4a0a1b5a532a5b154b1a2b1a0b1b251a0514051b4a021303210a1b5a53254b1a0514051b4a0a3b2a5b154b1a0b1b251a051b4a021303210a1b5a532a5b1a2b1b251a051405121303210a1b58253a3b2a0b2a532a5b154b1a2b1b251542121303210a1b8a8b7a1b5a3b2a532b781b251b690b46021307120321071537053a3b2a2b1b351b251b05121505310 box21995_12_gram20_run0_eq (run_from_eq row21995Orientation.signs 32 13 0x54b14051b4a054b1a0b1a0514051b4a0a1b5a532a5b154b1a2b1a0b1b251a0514051b4a021303210a1b5a53254b1a0514051b4a0a3b2a5b154b1a0b1b251a051b4a021303210a1b5a532a5b1a2b1b251a051405121303210a1b5 box21995_12_gram20_run32_eq (box21995_12_gram20_run64_eq))

private def box21995_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram20_run64 0 0 1 11 (65327070464303) false).map Grid.toRows)
private def box21995_12_gram20_left : Option (Grid 12) := box21995_12_gram20_leftRows.map Grid.ofRows
private theorem box21995_12_gram20_left_eq : splitChild? row21995Orientation.signs box21995_12_gram20_run64 0 0 1 11 (65327070464303) false = box21995_12_gram20_left := by decide +kernel

private def box21995_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram20_run64 0 0 1 11 (65327070464303) true).map Grid.toRows)
private def box21995_12_gram20_right : Option (Grid 12) := box21995_12_gram20_rightRows.map Grid.ofRows
private theorem box21995_12_gram20_right_eq : splitChild? row21995Orientation.signs box21995_12_gram20_run64 0 0 1 11 (65327070464303) true = box21995_12_gram20_right := by decide +kernel

private def box21995_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram20_left.bind (run row21995Orientation.signs 32 0x804343624361423161b0b69063b943b8429661b49283908363a284b1a2b1b48194b0b49094609840b640a64084baa1b8a1b481b480b440b1b481a051b460946084baa3b8a5b184b1b481405194b0b4a0b46084baa16484b154b14051a6b0b4a0b46054b1a0b140b18451a051b4a0b46084a7a16498b3a8b1a5b174b1a0b14051a6b061b0b690b310a1b8a1b5a3b2a0b254b1a0b1b351b251b051))).map Grid.toRows)
private def box21995_12_gram21_run0 : Option (Grid 12) := box21995_12_gram21_run0Rows.map Grid.ofRows
private theorem box21995_12_gram21_run0_eq : (box21995_12_gram20_left.bind (run row21995Orientation.signs 32 0x804343624361423161b0b69063b943b8429661b49283908363a284b1a2b1b48194b0b49094609840b640a64084baa1b8a1b481b480b440b1b481a051b460946084baa3b8a5b184b1b481405194b0b4a0b46084baa16484b154b14051a6b0b4a0b46054b1a0b140b18451a051b4a0b46084a7a16498b3a8b1a5b174b1a0b14051a6b061b0b690b310a1b8a1b5a3b2a0b254b1a0b1b351b251b051)) = box21995_12_gram21_run0 := by decide +kernel

private def box21995_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram21_run0.bind (run row21995Orientation.signs 32 0x804343624361423161b0b69063b943b8429661b49283908363a284b1a2b1b48194b0b49094609840b640a64084baa1b8a1b481b480b440b1b481a051b460946084baa3b8a5b184b1b481405194b0b4a0b46084baa16484b154b1))).map Grid.toRows)
private def box21995_12_gram21_run32 : Option (Grid 12) := box21995_12_gram21_run32Rows.map Grid.ofRows
private theorem box21995_12_gram21_run32_eq : (box21995_12_gram21_run0.bind (run row21995Orientation.signs 32 0x804343624361423161b0b69063b943b8429661b49283908363a284b1a2b1b48194b0b49094609840b640a64084baa1b8a1b481b480b440b1b481a051b460946084baa3b8a5b184b1b481405194b0b4a0b46084baa16484b154b1)) = box21995_12_gram21_run32 := by decide +kernel

private def box21995_12_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram21_run32.bind (run row21995Orientation.signs 13 0x804343624361423161b0b69063b943b8429661b49283908363a2))).map Grid.toRows)
private def box21995_12_gram21_run64 : Option (Grid 12) := box21995_12_gram21_run64Rows.map Grid.ofRows
private theorem box21995_12_gram21_run64_eq : (box21995_12_gram21_run32.bind (run row21995Orientation.signs 13 0x804343624361423161b0b69063b943b8429661b49283908363a2)) = box21995_12_gram21_run64 := by decide +kernel

private theorem box21995_12_gram21_run : box21995_12_gram20_left.bind (run row21995Orientation.signs 77 0x804343624361423161b0b69063b943b8429661b49283908363a284b1a2b1b48194b0b49094609840b640a64084baa1b8a1b481b480b440b1b481a051b460946084baa3b8a5b184b1b481405194b0b4a0b46084baa16484b154b14051a6b0b4a0b46054b1a0b140b18451a051b4a0b46084a7a16498b3a8b1a5b174b1a0b14051a6b061b0b690b310a1b8a1b5a3b2a0b254b1a0b1b351b251b051) = box21995_12_gram21_run64 :=
  run_from_eq row21995Orientation.signs 32 45 0x804343624361423161b0b69063b943b8429661b49283908363a284b1a2b1b48194b0b49094609840b640a64084baa1b8a1b481b480b440b1b481a051b460946084baa3b8a5b184b1b481405194b0b4a0b46084baa16484b154b14051a6b0b4a0b46054b1a0b140b18451a051b4a0b46084a7a16498b3a8b1a5b174b1a0b14051a6b061b0b690b310a1b8a1b5a3b2a0b254b1a0b1b351b251b051 box21995_12_gram21_run0_eq (run_from_eq row21995Orientation.signs 32 13 0x804343624361423161b0b69063b943b8429661b49283908363a284b1a2b1b48194b0b49094609840b640a64084baa1b8a1b481b480b440b1b481a051b460946084baa3b8a5b184b1b481405194b0b4a0b46084baa16484b154b1 box21995_12_gram21_run32_eq (box21995_12_gram21_run64_eq))

def box21995_12_gram21 : Tree 12 := .close 77 0x804343624361423161b0b69063b943b8429661b49283908363a284b1a2b1b48194b0b49094609840b640a64084baa1b8a1b481b480b440b1b481a051b460946084baa3b8a5b184b1b481405194b0b4a0b46084baa16484b154b14051a6b0b4a0b46054b1a0b140b18451a051b4a0b46084a7a16498b3a8b1a5b174b1a0b14051a6b061b0b690b310a1b8a1b5a3b2a0b254b1a0b1b351b251b051
private theorem box21995_12_gram21_checked : box21995_12_gram21.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram21_run (by decide +kernel)

private def box21995_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram20_right.bind (run row21995Orientation.signs 32 0x84bab4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba84b154b14051b4a0b46054b1a0b184514051b4a0b46084a7a16474b154b14051a6b0b4a0b46054b1a0b14051b4a0b460a16454b14051a6b0b4a0b46061b2a0b254b1a0b14051b4a0b690b460b210a1b8a0b254b1a0b1b251b0514051b4a0))).map Grid.toRows)
private def box21995_12_gram22_run0 : Option (Grid 12) := box21995_12_gram22_run0Rows.map Grid.ofRows
private theorem box21995_12_gram22_run0_eq : (box21995_12_gram20_right.bind (run row21995Orientation.signs 32 0x84bab4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba84b154b14051b4a0b46054b1a0b184514051b4a0b46084a7a16474b154b14051a6b0b4a0b46054b1a0b14051b4a0b460a16454b14051a6b0b4a0b46061b2a0b254b1a0b14051b4a0b690b460b210a1b8a0b254b1a0b1b251b0514051b4a0)) = box21995_12_gram22_run0 := by decide +kernel

private def box21995_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram22_run0.bind (run row21995Orientation.signs 32 0x84bab4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba84b154b14051b4a0b46054b1a0b184514051b4a0b46084a7a16474b154b1))).map Grid.toRows)
private def box21995_12_gram22_run32 : Option (Grid 12) := box21995_12_gram22_run32Rows.map Grid.ofRows
private theorem box21995_12_gram22_run32_eq : (box21995_12_gram22_run0.bind (run row21995Orientation.signs 32 0x84bab4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba84b154b14051b4a0b46054b1a0b184514051b4a0b46084a7a16474b154b1)) = box21995_12_gram22_run32 := by decide +kernel

private def box21995_12_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram22_run32.bind (run row21995Orientation.signs 8 0x84bab4814051b46084ba54b1b4814051))).map Grid.toRows)
private def box21995_12_gram22_run64 : Option (Grid 12) := box21995_12_gram22_run64Rows.map Grid.ofRows
private theorem box21995_12_gram22_run64_eq : (box21995_12_gram22_run32.bind (run row21995Orientation.signs 8 0x84bab4814051b46084ba54b1b4814051)) = box21995_12_gram22_run64 := by decide +kernel

private theorem box21995_12_gram22_run : box21995_12_gram20_right.bind (run row21995Orientation.signs 72 0x84bab4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba84b154b14051b4a0b46054b1a0b184514051b4a0b46084a7a16474b154b14051a6b0b4a0b46054b1a0b14051b4a0b460a16454b14051a6b0b4a0b46061b2a0b254b1a0b14051b4a0b690b460b210a1b8a0b254b1a0b1b251b0514051b4a0) = box21995_12_gram22_run64 :=
  run_from_eq row21995Orientation.signs 32 40 0x84bab4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba84b154b14051b4a0b46054b1a0b184514051b4a0b46084a7a16474b154b14051a6b0b4a0b46054b1a0b14051b4a0b460a16454b14051a6b0b4a0b46061b2a0b254b1a0b14051b4a0b690b460b210a1b8a0b254b1a0b1b251b0514051b4a0 box21995_12_gram22_run0_eq (run_from_eq row21995Orientation.signs 32 8 0x84bab4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba84b154b14051b4a0b46054b1a0b184514051b4a0b46084a7a16474b154b1 box21995_12_gram22_run32_eq (box21995_12_gram22_run64_eq))

private def box21995_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram22_run64 0 0 0 5 (170997806389438) false).map Grid.toRows)
private def box21995_12_gram22_left : Option (Grid 12) := box21995_12_gram22_leftRows.map Grid.ofRows
private theorem box21995_12_gram22_left_eq : splitChild? row21995Orientation.signs box21995_12_gram22_run64 0 0 0 5 (170997806389438) false = box21995_12_gram22_left := by decide +kernel

private def box21995_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram22_run64 0 0 0 5 (170997806389438) true).map Grid.toRows)
private def box21995_12_gram22_right : Option (Grid 12) := box21995_12_gram22_rightRows.map Grid.ofRows
private theorem box21995_12_gram22_right_eq : splitChild? row21995Orientation.signs box21995_12_gram22_run64 0 0 0 5 (170997806389438) true = box21995_12_gram22_right := by decide +kernel

private def box21995_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram22_left.bind (run row21995Orientation.signs 32 0xa16461b2b642a6b142b1b4a1b251b69021502130b2103210a1b8429661a4a16492b392a39083805361b2b352813282b1b251b3215021a6b094b0b690b640213053203210a3b8a1b898b3a0b2813282b1a0b1b481b351b251b051405121505310))).map Grid.toRows)
private def box21995_12_gram23_run0 : Option (Grid 12) := box21995_12_gram23_run0Rows.map Grid.ofRows
private theorem box21995_12_gram23_run0_eq : (box21995_12_gram22_left.bind (run row21995Orientation.signs 32 0xa16461b2b642a6b142b1b4a1b251b69021502130b2103210a1b8429661a4a16492b392a39083805361b2b352813282b1b251b3215021a6b094b0b690b640213053203210a3b8a1b898b3a0b2813282b1a0b1b481b351b251b051405121505310)) = box21995_12_gram23_run0 := by decide +kernel

private def box21995_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram23_run0.bind (run row21995Orientation.signs 16 0xa16461b2b642a6b142b1b4a1b251b69021502130b2103210a1b8429661a4a164))).map Grid.toRows)
private def box21995_12_gram23_run32 : Option (Grid 12) := box21995_12_gram23_run32Rows.map Grid.ofRows
private theorem box21995_12_gram23_run32_eq : (box21995_12_gram23_run0.bind (run row21995Orientation.signs 16 0xa16461b2b642a6b142b1b4a1b251b69021502130b2103210a1b8429661a4a164)) = box21995_12_gram23_run32 := by decide +kernel

private theorem box21995_12_gram23_run : box21995_12_gram22_left.bind (run row21995Orientation.signs 48 0xa16461b2b642a6b142b1b4a1b251b69021502130b2103210a1b8429661a4a16492b392a39083805361b2b352813282b1b251b3215021a6b094b0b690b640213053203210a3b8a1b898b3a0b2813282b1a0b1b481b351b251b051405121505310) = box21995_12_gram23_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0xa16461b2b642a6b142b1b4a1b251b69021502130b2103210a1b8429661a4a16492b392a39083805361b2b352813282b1b251b3215021a6b094b0b690b640213053203210a3b8a1b898b3a0b2813282b1a0b1b481b351b251b051405121505310 box21995_12_gram23_run0_eq (box21995_12_gram23_run32_eq)

def box21995_12_gram23 : Tree 12 := .close 48 0xa16461b2b642a6b142b1b4a1b251b69021502130b2103210a1b8429661a4a16492b392a39083805361b2b352813282b1b251b3215021a6b094b0b690b640213053203210a3b8a1b898b3a0b2813282b1a0b1b481b351b251b051405121505310
private theorem box21995_12_gram23_checked : box21995_12_gram23.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram23_run (by decide +kernel)

private def box21995_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram22_right.bind (run row21995Orientation.signs 32 0x312032b9219661b4b264926492a342a3a243914361b243a24362a342a2b142b1b481b251432194b091b0b690b4909460b6402130321084ba63b9a3b843b8a1b84296a1b492a3928390838253805363a28132a2b182b140b1b481b25194b0b460b640a6402130b310321084baa3b898b382538153a0b140b1b481b351b051b46021505310))).map Grid.toRows)
private def box21995_12_gram24_run0 : Option (Grid 12) := box21995_12_gram24_run0Rows.map Grid.ofRows
private theorem box21995_12_gram24_run0_eq : (box21995_12_gram22_right.bind (run row21995Orientation.signs 32 0x312032b9219661b4b264926492a342a3a243914361b243a24362a342a2b142b1b481b251432194b091b0b690b4909460b6402130321084ba63b9a3b843b8a1b84296a1b492a3928390838253805363a28132a2b182b140b1b481b25194b0b460b640a6402130b310321084baa3b898b382538153a0b140b1b481b351b051b46021505310)) = box21995_12_gram24_run0 := by decide +kernel

private def box21995_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram24_run0.bind (run row21995Orientation.signs 32 0x312032b9219661b4b264926492a342a3a243914361b243a24362a342a2b142b1b481b251432194b091b0b690b4909460b6402130321084ba63b9a3b843b8a1b84296a1b4))).map Grid.toRows)
private def box21995_12_gram24_run32 : Option (Grid 12) := box21995_12_gram24_run32Rows.map Grid.ofRows
private theorem box21995_12_gram24_run32_eq : (box21995_12_gram24_run0.bind (run row21995Orientation.signs 32 0x312032b9219661b4b264926492a342a3a243914361b243a24362a342a2b142b1b481b251432194b091b0b690b4909460b6402130321084ba63b9a3b843b8a1b84296a1b4)) = box21995_12_gram24_run32 := by decide +kernel

private def box21995_12_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram24_run32.bind (run row21995Orientation.signs 2 0x312032b9))).map Grid.toRows)
private def box21995_12_gram24_run64 : Option (Grid 12) := box21995_12_gram24_run64Rows.map Grid.ofRows
private theorem box21995_12_gram24_run64_eq : (box21995_12_gram24_run32.bind (run row21995Orientation.signs 2 0x312032b9)) = box21995_12_gram24_run64 := by decide +kernel

private theorem box21995_12_gram24_run : box21995_12_gram22_right.bind (run row21995Orientation.signs 66 0x312032b9219661b4b264926492a342a3a243914361b243a24362a342a2b142b1b481b251432194b091b0b690b4909460b6402130321084ba63b9a3b843b8a1b84296a1b492a3928390838253805363a28132a2b182b140b1b481b25194b0b460b640a6402130b310321084baa3b898b382538153a0b140b1b481b351b051b46021505310) = box21995_12_gram24_run64 :=
  run_from_eq row21995Orientation.signs 32 34 0x312032b9219661b4b264926492a342a3a243914361b243a24362a342a2b142b1b481b251432194b091b0b690b4909460b6402130321084ba63b9a3b843b8a1b84296a1b492a3928390838253805363a28132a2b182b140b1b481b25194b0b460b640a6402130b310321084baa3b898b382538153a0b140b1b481b351b051b46021505310 box21995_12_gram24_run0_eq (run_from_eq row21995Orientation.signs 32 2 0x312032b9219661b4b264926492a342a3a243914361b243a24362a342a2b142b1b481b251432194b091b0b690b4909460b6402130321084ba63b9a3b843b8a1b84296a1b4 box21995_12_gram24_run32_eq (box21995_12_gram24_run64_eq))

def box21995_12_gram24 : Tree 12 := .close 66 0x312032b9219661b4b264926492a342a3a243914361b243a24362a342a2b142b1b481b251432194b091b0b690b4909460b6402130321084ba63b9a3b843b8a1b84296a1b492a3928390838253805363a28132a2b182b140b1b481b25194b0b460b640a6402130b310321084baa3b898b382538153a0b140b1b481b351b051b46021505310
private theorem box21995_12_gram24_checked : box21995_12_gram24.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram24_run (by decide +kernel)

def box21995_12_gram22 : Tree 12 := .split 72 0x84bab4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba54b1b4814051b46084ba84b154b14051b4a0b46054b1a0b184514051b4a0b46084a7a16474b154b14051a6b0b4a0b46054b1a0b14051b4a0b460a16454b14051a6b0b4a0b46061b2a0b254b1a0b14051b4a0b690b460b210a1b8a0b254b1a0b1b251b0514051b4a0 0 5 (170997806389438) box21995_12_gram23 box21995_12_gram24
private theorem box21995_12_gram22_checked : box21995_12_gram22.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram22_run box21995_12_gram22_left_eq box21995_12_gram22_right_eq box21995_12_gram23_checked box21995_12_gram24_checked

def box21995_12_gram20 : Tree 12 := .split 77 0x54b14051b4a054b1a0b1a0514051b4a0a1b5a532a5b154b1a2b1a0b1b251a0514051b4a021303210a1b5a53254b1a0514051b4a0a3b2a5b154b1a0b1b251a051b4a021303210a1b5a532a5b1a2b1b251a051405121303210a1b58253a3b2a0b2a532a5b154b1a2b1b251542121303210a1b8a8b7a1b5a3b2a532b781b251b690b46021307120321071537053a3b2a2b1b351b251b05121505310 1 11 (65327070464303) box21995_12_gram21 box21995_12_gram22
private theorem box21995_12_gram20_checked : box21995_12_gram20.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram20_run box21995_12_gram20_left_eq box21995_12_gram20_right_eq box21995_12_gram21_checked box21995_12_gram22_checked

private def box21995_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram19_right.bind (run row21995Orientation.signs 17 0xa1b8a8b7a1b5b781a53271327120321073857053a3b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_12_gram25_run0 : Option (Grid 12) := box21995_12_gram25_run0Rows.map Grid.ofRows
private theorem box21995_12_gram25_run0_eq : (box21995_12_gram19_right.bind (run row21995Orientation.signs 17 0xa1b8a8b7a1b5b781a53271327120321073857053a3b2a0b2b351b251b05121505310)) = box21995_12_gram25_run0 := by decide +kernel

private theorem box21995_12_gram25_run : box21995_12_gram19_right.bind (run row21995Orientation.signs 17 0xa1b8a8b7a1b5b781a53271327120321073857053a3b2a0b2b351b251b05121505310) = box21995_12_gram25_run0 :=
  box21995_12_gram25_run0_eq

private def box21995_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram25_run0 0 0 1 11 (65327070464303) false).map Grid.toRows)
private def box21995_12_gram25_left : Option (Grid 12) := box21995_12_gram25_leftRows.map Grid.ofRows
private theorem box21995_12_gram25_left_eq : splitChild? row21995Orientation.signs box21995_12_gram25_run0 0 0 1 11 (65327070464303) false = box21995_12_gram25_left := by decide +kernel

private def box21995_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram25_run0 0 0 1 11 (65327070464303) true).map Grid.toRows)
private def box21995_12_gram25_right : Option (Grid 12) := box21995_12_gram25_rightRows.map Grid.ofRows
private theorem box21995_12_gram25_right_eq : splitChild? row21995Orientation.signs box21995_12_gram25_run0 0 0 1 11 (65327070464303) true = box21995_12_gram25_right := by decide +kernel

private def box21995_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram25_left.bind (run row21995Orientation.signs 32 0x31606130631063b961a4a632a341b64063b9a3b843b8b4814351b64084ba40b1b4a0b46084b154b1a2b140b18451b4a0b46084a774b154b1a0b140b1b4a0b690b460b310a1b8a1b5a8b1a0b1b251b051))).map Grid.toRows)
private def box21995_12_gram26_run0 : Option (Grid 12) := box21995_12_gram26_run0Rows.map Grid.ofRows
private theorem box21995_12_gram26_run0_eq : (box21995_12_gram25_left.bind (run row21995Orientation.signs 32 0x31606130631063b961a4a632a341b64063b9a3b843b8b4814351b64084ba40b1b4a0b46084b154b1a2b140b18451b4a0b46084a774b154b1a0b140b1b4a0b690b460b310a1b8a1b5a8b1a0b1b251b051)) = box21995_12_gram26_run0 := by decide +kernel

private def box21995_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram26_run0.bind (run row21995Orientation.signs 8 0x31606130631063b961a4a632a341b640))).map Grid.toRows)
private def box21995_12_gram26_run32 : Option (Grid 12) := box21995_12_gram26_run32Rows.map Grid.ofRows
private theorem box21995_12_gram26_run32_eq : (box21995_12_gram26_run0.bind (run row21995Orientation.signs 8 0x31606130631063b961a4a632a341b640)) = box21995_12_gram26_run32 := by decide +kernel

private theorem box21995_12_gram26_run : box21995_12_gram25_left.bind (run row21995Orientation.signs 40 0x31606130631063b961a4a632a341b64063b9a3b843b8b4814351b64084ba40b1b4a0b46084b154b1a2b140b18451b4a0b46084a774b154b1a0b140b1b4a0b690b460b310a1b8a1b5a8b1a0b1b251b051) = box21995_12_gram26_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0x31606130631063b961a4a632a341b64063b9a3b843b8b4814351b64084ba40b1b4a0b46084b154b1a2b140b18451b4a0b46084a774b154b1a0b140b1b4a0b690b460b310a1b8a1b5a8b1a0b1b251b051 box21995_12_gram26_run0_eq (box21995_12_gram26_run32_eq)

def box21995_12_gram26 : Tree 12 := .close 40 0x31606130631063b961a4a632a341b64063b9a3b843b8b4814351b64084ba40b1b4a0b46084b154b1a2b140b18451b4a0b46084a774b154b1a0b140b1b4a0b690b460b310a1b8a1b5a8b1a0b1b251b051
private theorem box21995_12_gram26_checked : box21995_12_gram26.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram26_run (by decide +kernel)

private def box21995_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram25_right.bind (run row21995Orientation.signs 32 0x5210216561a465848653a632653285b184b154b1a2b1b481a341634161b0b690b4909460864084ba81ba63b943b8a1b8a1b481b4908365b184b140b1b4814351b4609840b64084ba80b440b1b48194b0b460946084baa3b840b1b481b46084ba40b1b4a0b46084b1a0b140b18451b4a0b46084a7a16486b174b154b1a0b140b1a6b043b0b4a0b460a1b598b3a532a2b1a0b140b161b0b4a0b690b460b310a3b8a1b8a8b1a0b1b351b251b051))).map Grid.toRows)
private def box21995_12_gram27_run0 : Option (Grid 12) := box21995_12_gram27_run0Rows.map Grid.ofRows
private theorem box21995_12_gram27_run0_eq : (box21995_12_gram25_right.bind (run row21995Orientation.signs 32 0x5210216561a465848653a632653285b184b154b1a2b1b481a341634161b0b690b4909460864084ba81ba63b943b8a1b8a1b481b4908365b184b140b1b4814351b4609840b64084ba80b440b1b48194b0b460946084baa3b840b1b481b46084ba40b1b4a0b46084b1a0b140b18451b4a0b46084a7a16486b174b154b1a0b140b1a6b043b0b4a0b460a1b598b3a532a2b1a0b140b161b0b4a0b690b460b310a3b8a1b8a8b1a0b1b351b251b051)) = box21995_12_gram27_run0 := by decide +kernel

private def box21995_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram27_run0.bind (run row21995Orientation.signs 32 0x5210216561a465848653a632653285b184b154b1a2b1b481a341634161b0b690b4909460864084ba81ba63b943b8a1b8a1b481b4908365b184b140b1b4814351b4609840b64084ba80b440b1b48194b0b460946084baa3b840b1b481b46084ba40b1b4a0b46084b1a0b140b1))).map Grid.toRows)
private def box21995_12_gram27_run32 : Option (Grid 12) := box21995_12_gram27_run32Rows.map Grid.ofRows
private theorem box21995_12_gram27_run32_eq : (box21995_12_gram27_run0.bind (run row21995Orientation.signs 32 0x5210216561a465848653a632653285b184b154b1a2b1b481a341634161b0b690b4909460864084ba81ba63b943b8a1b8a1b481b4908365b184b140b1b4814351b4609840b64084ba80b440b1b48194b0b460946084baa3b840b1b481b46084ba40b1b4a0b46084b1a0b140b1)) = box21995_12_gram27_run32 := by decide +kernel

private def box21995_12_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram27_run32.bind (run row21995Orientation.signs 22 0x5210216561a465848653a632653285b184b154b1a2b1b481a341634161b0b690b4909460864084ba81ba63b9))).map Grid.toRows)
private def box21995_12_gram27_run64 : Option (Grid 12) := box21995_12_gram27_run64Rows.map Grid.ofRows
private theorem box21995_12_gram27_run64_eq : (box21995_12_gram27_run32.bind (run row21995Orientation.signs 22 0x5210216561a465848653a632653285b184b154b1a2b1b481a341634161b0b690b4909460864084ba81ba63b9)) = box21995_12_gram27_run64 := by decide +kernel

private theorem box21995_12_gram27_run : box21995_12_gram25_right.bind (run row21995Orientation.signs 86 0x5210216561a465848653a632653285b184b154b1a2b1b481a341634161b0b690b4909460864084ba81ba63b943b8a1b8a1b481b4908365b184b140b1b4814351b4609840b64084ba80b440b1b48194b0b460946084baa3b840b1b481b46084ba40b1b4a0b46084b1a0b140b18451b4a0b46084a7a16486b174b154b1a0b140b1a6b043b0b4a0b460a1b598b3a532a2b1a0b140b161b0b4a0b690b460b310a3b8a1b8a8b1a0b1b351b251b051) = box21995_12_gram27_run64 :=
  run_from_eq row21995Orientation.signs 32 54 0x5210216561a465848653a632653285b184b154b1a2b1b481a341634161b0b690b4909460864084ba81ba63b943b8a1b8a1b481b4908365b184b140b1b4814351b4609840b64084ba80b440b1b48194b0b460946084baa3b840b1b481b46084ba40b1b4a0b46084b1a0b140b18451b4a0b46084a7a16486b174b154b1a0b140b1a6b043b0b4a0b460a1b598b3a532a2b1a0b140b161b0b4a0b690b460b310a3b8a1b8a8b1a0b1b351b251b051 box21995_12_gram27_run0_eq (run_from_eq row21995Orientation.signs 32 22 0x5210216561a465848653a632653285b184b154b1a2b1b481a341634161b0b690b4909460864084ba81ba63b943b8a1b8a1b481b4908365b184b140b1b4814351b4609840b64084ba80b440b1b48194b0b460946084baa3b840b1b481b46084ba40b1b4a0b46084b1a0b140b1 box21995_12_gram27_run32_eq (box21995_12_gram27_run64_eq))

def box21995_12_gram27 : Tree 12 := .close 86 0x5210216561a465848653a632653285b184b154b1a2b1b481a341634161b0b690b4909460864084ba81ba63b943b8a1b8a1b481b4908365b184b140b1b4814351b4609840b64084ba80b440b1b48194b0b460946084baa3b840b1b481b46084ba40b1b4a0b46084b1a0b140b18451b4a0b46084a7a16486b174b154b1a0b140b1a6b043b0b4a0b460a1b598b3a532a2b1a0b140b161b0b4a0b690b460b310a3b8a1b8a8b1a0b1b351b251b051
private theorem box21995_12_gram27_checked : box21995_12_gram27.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram27_run (by decide +kernel)

def box21995_12_gram25 : Tree 12 := .split 17 0xa1b8a8b7a1b5b781a53271327120321073857053a3b2a0b2b351b251b05121505310 1 11 (65327070464303) box21995_12_gram26 box21995_12_gram27
private theorem box21995_12_gram25_checked : box21995_12_gram25.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram25_run box21995_12_gram25_left_eq box21995_12_gram25_right_eq box21995_12_gram26_checked box21995_12_gram27_checked

def box21995_12_gram19 : Tree 12 := .split 1 0xb310 0 5 (176368198323610) box21995_12_gram20 box21995_12_gram25
theorem box21995_12_gram19_checked : box21995_12_gram19.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram19_run box21995_12_gram19_left_eq box21995_12_gram19_right_eq box21995_12_gram20_checked box21995_12_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
