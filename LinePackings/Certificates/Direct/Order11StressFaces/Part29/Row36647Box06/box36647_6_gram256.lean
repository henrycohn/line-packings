module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

/-! # Gram checks for row 36647 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_6_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram216_right.bind (run row36647Orientation.signs 5 0x927676a5a75221a5a265))).map Grid.toRows)
private def box36647_6_gram256_run0 : Option (Grid 11) := box36647_6_gram256_run0Rows.map Grid.ofRows
private theorem box36647_6_gram256_run0_eq : (box36647_6_gram216_right.bind (run row36647Orientation.signs 5 0x927676a5a75221a5a265)) = box36647_6_gram256_run0 := by decide +kernel

private theorem box36647_6_gram256_run : box36647_6_gram216_right.bind (run row36647Orientation.signs 5 0x927676a5a75221a5a265) = box36647_6_gram256_run0 :=
  box36647_6_gram256_run0_eq

private def box36647_6_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram256_run0 0 0 4 5 (19150761106380) false).map Grid.toRows)
private def box36647_6_gram256_left : Option (Grid 11) := box36647_6_gram256_leftRows.map Grid.ofRows
private theorem box36647_6_gram256_left_eq : splitChild? row36647Orientation.signs box36647_6_gram256_run0 0 0 4 5 (19150761106380) false = box36647_6_gram256_left := by decide +kernel

private def box36647_6_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram256_run0 0 0 4 5 (19150761106380) true).map Grid.toRows)
private def box36647_6_gram256_right : Option (Grid 11) := box36647_6_gram256_rightRows.map Grid.ofRows
private theorem box36647_6_gram256_right_eq : splitChild? row36647Orientation.signs box36647_6_gram256_run0 0 0 4 5 (19150761106380) true = box36647_6_gram256_right := by decide +kernel

private def box36647_6_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram256_left.bind (run row36647Orientation.signs 5 0x90419154a45140515041))).map Grid.toRows)
private def box36647_6_gram257_run0 : Option (Grid 11) := box36647_6_gram257_run0Rows.map Grid.ofRows
private theorem box36647_6_gram257_run0_eq : (box36647_6_gram256_left.bind (run row36647Orientation.signs 5 0x90419154a45140515041)) = box36647_6_gram257_run0 := by decide +kernel

private theorem box36647_6_gram257_run : box36647_6_gram256_left.bind (run row36647Orientation.signs 5 0x90419154a45140515041) = box36647_6_gram257_run0 :=
  box36647_6_gram257_run0_eq

private def box36647_6_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram257_run0 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram257_left : Option (Grid 11) := box36647_6_gram257_leftRows.map Grid.ofRows
private theorem box36647_6_gram257_left_eq : splitChild? row36647Orientation.signs box36647_6_gram257_run0 0 0 4 6 (-171787356780043) false = box36647_6_gram257_left := by decide +kernel

private def box36647_6_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram257_run0 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram257_right : Option (Grid 11) := box36647_6_gram257_rightRows.map Grid.ofRows
private theorem box36647_6_gram257_right_eq : splitChild? row36647Orientation.signs box36647_6_gram257_run0 0 0 4 6 (-171787356780043) true = box36647_6_gram257_right := by decide +kernel

private def box36647_6_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram257_left.bind (run row36647Orientation.signs 3 0x429686946194))).map Grid.toRows)
private def box36647_6_gram258_run0 : Option (Grid 11) := box36647_6_gram258_run0Rows.map Grid.ofRows
private theorem box36647_6_gram258_run0_eq : (box36647_6_gram257_left.bind (run row36647Orientation.signs 3 0x429686946194)) = box36647_6_gram258_run0 := by decide +kernel

private theorem box36647_6_gram258_run : box36647_6_gram257_left.bind (run row36647Orientation.signs 3 0x429686946194) = box36647_6_gram258_run0 :=
  box36647_6_gram258_run0_eq

private def box36647_6_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram258_run0 0 0 5 6 (184507073086180) false).map Grid.toRows)
private def box36647_6_gram258_left : Option (Grid 11) := box36647_6_gram258_leftRows.map Grid.ofRows
private theorem box36647_6_gram258_left_eq : splitChild? row36647Orientation.signs box36647_6_gram258_run0 0 0 5 6 (184507073086180) false = box36647_6_gram258_left := by decide +kernel

private def box36647_6_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram258_run0 0 0 5 6 (184507073086180) true).map Grid.toRows)
private def box36647_6_gram258_right : Option (Grid 11) := box36647_6_gram258_rightRows.map Grid.ofRows
private theorem box36647_6_gram258_right_eq : splitChild? row36647Orientation.signs box36647_6_gram258_run0 0 0 5 6 (184507073086180) true = box36647_6_gram258_right := by decide +kernel

private def box36647_6_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram258_left.bind (run row36647Orientation.signs 8 0x85a64276749676a5a75282a621a5a265))).map Grid.toRows)
private def box36647_6_gram259_run0 : Option (Grid 11) := box36647_6_gram259_run0Rows.map Grid.ofRows
private theorem box36647_6_gram259_run0_eq : (box36647_6_gram258_left.bind (run row36647Orientation.signs 8 0x85a64276749676a5a75282a621a5a265)) = box36647_6_gram259_run0 := by decide +kernel

private theorem box36647_6_gram259_run : box36647_6_gram258_left.bind (run row36647Orientation.signs 8 0x85a64276749676a5a75282a621a5a265) = box36647_6_gram259_run0 :=
  box36647_6_gram259_run0_eq

private def box36647_6_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram259_run0 0 0 4 5 (6431044800242) false).map Grid.toRows)
private def box36647_6_gram259_left : Option (Grid 11) := box36647_6_gram259_leftRows.map Grid.ofRows
private theorem box36647_6_gram259_left_eq : splitChild? row36647Orientation.signs box36647_6_gram259_run0 0 0 4 5 (6431044800242) false = box36647_6_gram259_left := by decide +kernel

private def box36647_6_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram259_run0 0 0 4 5 (6431044800242) true).map Grid.toRows)
private def box36647_6_gram259_right : Option (Grid 11) := box36647_6_gram259_rightRows.map Grid.ofRows
private theorem box36647_6_gram259_right_eq : splitChild? row36647Orientation.signs box36647_6_gram259_run0 0 0 4 5 (6431044800242) true = box36647_6_gram259_right := by decide +kernel

private def box36647_6_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram259_left.bind (run row36647Orientation.signs 8 0x821086a58154805485a686a59854405185a686a55062605285a686a585a686a585a686a585a686a580959854905450626052405185a686a5a4659564915450626052a4515041))).map Grid.toRows)
private def box36647_6_gram260_run0 : Option (Grid 11) := box36647_6_gram260_run0Rows.map Grid.ofRows
private theorem box36647_6_gram260_run0_eq : (box36647_6_gram259_left.bind (run row36647Orientation.signs 8 0x821086a58154805485a686a59854405185a686a55062605285a686a585a686a585a686a585a686a580959854905450626052405185a686a5a4659564915450626052a4515041)) = box36647_6_gram260_run0 := by decide +kernel

private def box36647_6_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram260_run0.bind (run row36647Orientation.signs 8 0x821086a58154805485a686a59854405185a686a55062605285a686a585a686a585a686a585a686a580959854905450626052405185a6))).map Grid.toRows)
private def box36647_6_gram260_run8 : Option (Grid 11) := box36647_6_gram260_run8Rows.map Grid.ofRows
private theorem box36647_6_gram260_run8_eq : (box36647_6_gram260_run0.bind (run row36647Orientation.signs 8 0x821086a58154805485a686a59854405185a686a55062605285a686a585a686a585a686a585a686a580959854905450626052405185a6)) = box36647_6_gram260_run8 := by decide +kernel

private def box36647_6_gram260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram260_run8.bind (run row36647Orientation.signs 8 0x821086a58154805485a686a59854405185a686a55062605285a686a585a686a585a686a585a6))).map Grid.toRows)
private def box36647_6_gram260_run16 : Option (Grid 11) := box36647_6_gram260_run16Rows.map Grid.ofRows
private theorem box36647_6_gram260_run16_eq : (box36647_6_gram260_run8.bind (run row36647Orientation.signs 8 0x821086a58154805485a686a59854405185a686a55062605285a686a585a686a585a686a585a6)) = box36647_6_gram260_run16 := by decide +kernel

private def box36647_6_gram260_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram260_run16.bind (run row36647Orientation.signs 8 0x821086a58154805485a686a59854405185a686a55062))).map Grid.toRows)
private def box36647_6_gram260_run24 : Option (Grid 11) := box36647_6_gram260_run24Rows.map Grid.ofRows
private theorem box36647_6_gram260_run24_eq : (box36647_6_gram260_run16.bind (run row36647Orientation.signs 8 0x821086a58154805485a686a59854405185a686a55062)) = box36647_6_gram260_run24 := by decide +kernel

private def box36647_6_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram260_run24.bind (run row36647Orientation.signs 3 0x821086a58154))).map Grid.toRows)
private def box36647_6_gram260_run32 : Option (Grid 11) := box36647_6_gram260_run32Rows.map Grid.ofRows
private theorem box36647_6_gram260_run32_eq : (box36647_6_gram260_run24.bind (run row36647Orientation.signs 3 0x821086a58154)) = box36647_6_gram260_run32 := by decide +kernel

private theorem box36647_6_gram260_run : box36647_6_gram259_left.bind (run row36647Orientation.signs 35 0x821086a58154805485a686a59854405185a686a55062605285a686a585a686a585a686a585a686a580959854905450626052405185a686a5a4659564915450626052a4515041) = box36647_6_gram260_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x821086a58154805485a686a59854405185a686a55062605285a686a585a686a585a686a585a686a580959854905450626052405185a686a5a4659564915450626052a4515041 box36647_6_gram260_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x821086a58154805485a686a59854405185a686a55062605285a686a585a686a585a686a585a686a580959854905450626052405185a6 box36647_6_gram260_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x821086a58154805485a686a59854405185a686a55062605285a686a585a686a585a686a585a6 box36647_6_gram260_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x821086a58154805485a686a59854405185a686a55062 box36647_6_gram260_run24_eq (box36647_6_gram260_run32_eq))))

private def box36647_6_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram260_run32 0 0 4 6 (-184507073086181) false).map Grid.toRows)
private def box36647_6_gram260_left : Option (Grid 11) := box36647_6_gram260_leftRows.map Grid.ofRows
private theorem box36647_6_gram260_left_eq : splitChild? row36647Orientation.signs box36647_6_gram260_run32 0 0 4 6 (-184507073086181) false = box36647_6_gram260_left := by decide +kernel

private def box36647_6_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram260_run32 0 0 4 6 (-184507073086181) true).map Grid.toRows)
private def box36647_6_gram260_right : Option (Grid 11) := box36647_6_gram260_rightRows.map Grid.ofRows
private theorem box36647_6_gram260_right_eq : splitChild? row36647Orientation.signs box36647_6_gram260_run32 0 0 4 6 (-184507073086181) true = box36647_6_gram260_right := by decide +kernel

private def box36647_6_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram260_left.bind (run row36647Orientation.signs 8 0xa6858694859498a2a982821082a985a692a681a686946194a964))).map Grid.toRows)
private def box36647_6_gram261_run0 : Option (Grid 11) := box36647_6_gram261_run0Rows.map Grid.ofRows
private theorem box36647_6_gram261_run0_eq : (box36647_6_gram260_left.bind (run row36647Orientation.signs 8 0xa6858694859498a2a982821082a985a692a681a686946194a964)) = box36647_6_gram261_run0 := by decide +kernel

private def box36647_6_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram261_run0.bind (run row36647Orientation.signs 5 0xa6858694859498a2a982))).map Grid.toRows)
private def box36647_6_gram261_run8 : Option (Grid 11) := box36647_6_gram261_run8Rows.map Grid.ofRows
private theorem box36647_6_gram261_run8_eq : (box36647_6_gram261_run0.bind (run row36647Orientation.signs 5 0xa6858694859498a2a982)) = box36647_6_gram261_run8 := by decide +kernel

private theorem box36647_6_gram261_run : box36647_6_gram260_left.bind (run row36647Orientation.signs 13 0xa6858694859498a2a982821082a985a692a681a686946194a964) = box36647_6_gram261_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0xa6858694859498a2a982821082a985a692a681a686946194a964 box36647_6_gram261_run0_eq (box36647_6_gram261_run8_eq)

def box36647_6_gram261 : Tree 11 := .close 13 0xa6858694859498a2a982821082a985a692a681a686946194a964
private theorem box36647_6_gram261_checked : box36647_6_gram261.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram260_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram261_run (by decide +kernel)

private def box36647_6_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram260_right.bind (run row36647Orientation.signs 8 0xa984a96498a2a482821082a992a892a681a6a46542656194a9646154))).map Grid.toRows)
private def box36647_6_gram262_run0 : Option (Grid 11) := box36647_6_gram262_run0Rows.map Grid.ofRows
private theorem box36647_6_gram262_run0_eq : (box36647_6_gram260_right.bind (run row36647Orientation.signs 8 0xa984a96498a2a482821082a992a892a681a6a46542656194a9646154)) = box36647_6_gram262_run0 := by decide +kernel

private def box36647_6_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram262_run0.bind (run row36647Orientation.signs 6 0xa984a96498a2a482821082a9))).map Grid.toRows)
private def box36647_6_gram262_run8 : Option (Grid 11) := box36647_6_gram262_run8Rows.map Grid.ofRows
private theorem box36647_6_gram262_run8_eq : (box36647_6_gram262_run0.bind (run row36647Orientation.signs 6 0xa984a96498a2a482821082a9)) = box36647_6_gram262_run8 := by decide +kernel

private theorem box36647_6_gram262_run : box36647_6_gram260_right.bind (run row36647Orientation.signs 14 0xa984a96498a2a482821082a992a892a681a6a46542656194a9646154) = box36647_6_gram262_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0xa984a96498a2a482821082a992a892a681a6a46542656194a9646154 box36647_6_gram262_run0_eq (box36647_6_gram262_run8_eq)

def box36647_6_gram262 : Tree 11 := .close 14 0xa984a96498a2a482821082a992a892a681a6a46542656194a9646154
private theorem box36647_6_gram262_checked : box36647_6_gram262.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram260_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram262_run (by decide +kernel)

def box36647_6_gram260 : Tree 11 := .split 35 0x821086a58154805485a686a59854405185a686a55062605285a686a585a686a585a686a585a686a580959854905450626052405185a686a5a4659564915450626052a4515041 4 6 (-184507073086181) box36647_6_gram261 box36647_6_gram262
private theorem box36647_6_gram260_checked : box36647_6_gram260.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram259_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram260_run box36647_6_gram260_left_eq box36647_6_gram260_right_eq box36647_6_gram261_checked box36647_6_gram262_checked

private def box36647_6_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram259_right.bind (run row36647Orientation.signs 8 0x86a55062a4526052405185a6429686a59254915485a6427686a5746595645062605242515041))).map Grid.toRows)
private def box36647_6_gram263_run0 : Option (Grid 11) := box36647_6_gram263_run0Rows.map Grid.ofRows
private theorem box36647_6_gram263_run0_eq : (box36647_6_gram259_right.bind (run row36647Orientation.signs 8 0x86a55062a4526052405185a6429686a59254915485a6427686a5746595645062605242515041)) = box36647_6_gram263_run0 := by decide +kernel

private def box36647_6_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram263_run0.bind (run row36647Orientation.signs 8 0x86a55062a4526052405185a6429686a59254915485a6))).map Grid.toRows)
private def box36647_6_gram263_run8 : Option (Grid 11) := box36647_6_gram263_run8Rows.map Grid.ofRows
private theorem box36647_6_gram263_run8_eq : (box36647_6_gram263_run0.bind (run row36647Orientation.signs 8 0x86a55062a4526052405185a6429686a59254915485a6)) = box36647_6_gram263_run8 := by decide +kernel

private def box36647_6_gram263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram263_run8.bind (run row36647Orientation.signs 3 0x86a55062a452))).map Grid.toRows)
private def box36647_6_gram263_run16 : Option (Grid 11) := box36647_6_gram263_run16Rows.map Grid.ofRows
private theorem box36647_6_gram263_run16_eq : (box36647_6_gram263_run8.bind (run row36647Orientation.signs 3 0x86a55062a452)) = box36647_6_gram263_run16 := by decide +kernel

private theorem box36647_6_gram263_run : box36647_6_gram259_right.bind (run row36647Orientation.signs 19 0x86a55062a4526052405185a6429686a59254915485a6427686a5746595645062605242515041) = box36647_6_gram263_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x86a55062a4526052405185a6429686a59254915485a6427686a5746595645062605242515041 box36647_6_gram263_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x86a55062a4526052405185a6429686a59254915485a6 box36647_6_gram263_run8_eq (box36647_6_gram263_run16_eq))

private def box36647_6_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram263_run16 0 0 4 6 (-184507073086181) false).map Grid.toRows)
private def box36647_6_gram263_left : Option (Grid 11) := box36647_6_gram263_leftRows.map Grid.ofRows
private theorem box36647_6_gram263_left_eq : splitChild? row36647Orientation.signs box36647_6_gram263_run16 0 0 4 6 (-184507073086181) false = box36647_6_gram263_left := by decide +kernel

private def box36647_6_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram263_run16 0 0 4 6 (-184507073086181) true).map Grid.toRows)
private def box36647_6_gram263_right : Option (Grid 11) := box36647_6_gram263_rightRows.map Grid.ofRows
private theorem box36647_6_gram263_right_eq : splitChild? row36647Orientation.signs box36647_6_gram263_run16 0 0 4 6 (-184507073086181) true = box36647_6_gram263_right := by decide +kernel

private def box36647_6_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram263_left.bind (run row36647Orientation.signs 8 0x40a8a465a065a08450848054a4526052504240818120821082a981a64296217686a56194a9649854925491548054506260525061804185a681a6a49586946194a96495646154))).map Grid.toRows)
private def box36647_6_gram264_run0 : Option (Grid 11) := box36647_6_gram264_run0Rows.map Grid.ofRows
private theorem box36647_6_gram264_run0_eq : (box36647_6_gram263_left.bind (run row36647Orientation.signs 8 0x40a8a465a065a08450848054a4526052504240818120821082a981a64296217686a56194a9649854925491548054506260525061804185a681a6a49586946194a96495646154)) = box36647_6_gram264_run0 := by decide +kernel

private def box36647_6_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram264_run0.bind (run row36647Orientation.signs 8 0x40a8a465a065a08450848054a4526052504240818120821082a981a64296217686a56194a96498549254915480545062605250618041))).map Grid.toRows)
private def box36647_6_gram264_run8 : Option (Grid 11) := box36647_6_gram264_run8Rows.map Grid.ofRows
private theorem box36647_6_gram264_run8_eq : (box36647_6_gram264_run0.bind (run row36647Orientation.signs 8 0x40a8a465a065a08450848054a4526052504240818120821082a981a64296217686a56194a96498549254915480545062605250618041)) = box36647_6_gram264_run8 := by decide +kernel

private def box36647_6_gram264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram264_run8.bind (run row36647Orientation.signs 8 0x40a8a465a065a08450848054a4526052504240818120821082a981a64296217686a56194a964))).map Grid.toRows)
private def box36647_6_gram264_run16 : Option (Grid 11) := box36647_6_gram264_run16Rows.map Grid.ofRows
private theorem box36647_6_gram264_run16_eq : (box36647_6_gram264_run8.bind (run row36647Orientation.signs 8 0x40a8a465a065a08450848054a4526052504240818120821082a981a64296217686a56194a964)) = box36647_6_gram264_run16 := by decide +kernel

private def box36647_6_gram264_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram264_run16.bind (run row36647Orientation.signs 8 0x40a8a465a065a08450848054a4526052504240818120))).map Grid.toRows)
private def box36647_6_gram264_run24 : Option (Grid 11) := box36647_6_gram264_run24Rows.map Grid.ofRows
private theorem box36647_6_gram264_run24_eq : (box36647_6_gram264_run16.bind (run row36647Orientation.signs 8 0x40a8a465a065a08450848054a4526052504240818120)) = box36647_6_gram264_run24 := by decide +kernel

private def box36647_6_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram264_run24.bind (run row36647Orientation.signs 3 0x40a8a465a065))).map Grid.toRows)
private def box36647_6_gram264_run32 : Option (Grid 11) := box36647_6_gram264_run32Rows.map Grid.ofRows
private theorem box36647_6_gram264_run32_eq : (box36647_6_gram264_run24.bind (run row36647Orientation.signs 3 0x40a8a465a065)) = box36647_6_gram264_run32 := by decide +kernel

private theorem box36647_6_gram264_run : box36647_6_gram263_left.bind (run row36647Orientation.signs 35 0x40a8a465a065a08450848054a4526052504240818120821082a981a64296217686a56194a9649854925491548054506260525061804185a681a6a49586946194a96495646154) = box36647_6_gram264_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x40a8a465a065a08450848054a4526052504240818120821082a981a64296217686a56194a9649854925491548054506260525061804185a681a6a49586946194a96495646154 box36647_6_gram264_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x40a8a465a065a08450848054a4526052504240818120821082a981a64296217686a56194a96498549254915480545062605250618041 box36647_6_gram264_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x40a8a465a065a08450848054a4526052504240818120821082a981a64296217686a56194a964 box36647_6_gram264_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x40a8a465a065a08450848054a4526052504240818120 box36647_6_gram264_run24_eq (box36647_6_gram264_run32_eq))))

def box36647_6_gram264 : Tree 11 := .close 35 0x40a8a465a065a08450848054a4526052504240818120821082a981a64296217686a56194a9649854925491548054506260525061804185a681a6a49586946194a96495646154
private theorem box36647_6_gram264_checked : box36647_6_gram264.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram263_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram264_run (by decide +kernel)

private def box36647_6_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram263_right.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a94296985492548054804185a981a9a964985491542176a465619495646154))).map Grid.toRows)
private def box36647_6_gram265_run0 : Option (Grid 11) := box36647_6_gram265_run0Rows.map Grid.ofRows
private theorem box36647_6_gram265_run0_eq : (box36647_6_gram263_right.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a94296985492548054804185a981a9a964985491542176a465619495646154)) = box36647_6_gram265_run0 := by decide +kernel

private def box36647_6_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram265_run0.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a94296985492548054804185a981a9))).map Grid.toRows)
private def box36647_6_gram265_run8 : Option (Grid 11) := box36647_6_gram265_run8Rows.map Grid.ofRows
private theorem box36647_6_gram265_run8_eq : (box36647_6_gram265_run0.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a94296985492548054804185a981a9)) = box36647_6_gram265_run8 := by decide +kernel

private def box36647_6_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram265_run8.bind (run row36647Orientation.signs 6 0x508450424081854181208210))).map Grid.toRows)
private def box36647_6_gram265_run16 : Option (Grid 11) := box36647_6_gram265_run16Rows.map Grid.ofRows
private theorem box36647_6_gram265_run16_eq : (box36647_6_gram265_run8.bind (run row36647Orientation.signs 6 0x508450424081854181208210)) = box36647_6_gram265_run16 := by decide +kernel

private theorem box36647_6_gram265_run : box36647_6_gram263_right.bind (run row36647Orientation.signs 22 0x50845042408185418120821082a94296985492548054804185a981a9a964985491542176a465619495646154) = box36647_6_gram265_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x50845042408185418120821082a94296985492548054804185a981a9a964985491542176a465619495646154 box36647_6_gram265_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x50845042408185418120821082a94296985492548054804185a981a9 box36647_6_gram265_run8_eq (box36647_6_gram265_run16_eq))

def box36647_6_gram265 : Tree 11 := .close 22 0x50845042408185418120821082a94296985492548054804185a981a9a964985491542176a465619495646154
private theorem box36647_6_gram265_checked : box36647_6_gram265.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram263_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram265_run (by decide +kernel)

def box36647_6_gram263 : Tree 11 := .split 19 0x86a55062a4526052405185a6429686a59254915485a6427686a5746595645062605242515041 4 6 (-184507073086181) box36647_6_gram264 box36647_6_gram265
private theorem box36647_6_gram263_checked : box36647_6_gram263.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram259_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram263_run box36647_6_gram263_left_eq box36647_6_gram263_right_eq box36647_6_gram264_checked box36647_6_gram265_checked

def box36647_6_gram259 : Tree 11 := .split 8 0x85a64276749676a5a75282a621a5a265 4 5 (6431044800242) box36647_6_gram260 box36647_6_gram263
private theorem box36647_6_gram259_checked : box36647_6_gram259.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram258_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram259_run box36647_6_gram259_left_eq box36647_6_gram259_right_eq box36647_6_gram260_checked box36647_6_gram263_checked

private def box36647_6_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram258_right.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a5a32185a64276317686a561756372506260524051327085a67496957686a576a521a5a1755062a7526052704185a682a67496a7657465a2657165))).map Grid.toRows)
private def box36647_6_gram266_run0 : Option (Grid 11) := box36647_6_gram266_run0Rows.map Grid.ofRows
private theorem box36647_6_gram266_run0_eq : (box36647_6_gram258_right.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a5a32185a64276317686a561756372506260524051327085a67496957686a576a521a5a1755062a7526052704185a682a67496a7657465a2657165)) = box36647_6_gram266_run0 := by decide +kernel

private def box36647_6_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram266_run0.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a5a32185a64276317686a561756372506260524051327085a67496957686a576a521a5a1755062a7526052))).map Grid.toRows)
private def box36647_6_gram266_run8 : Option (Grid 11) := box36647_6_gram266_run8Rows.map Grid.ofRows
private theorem box36647_6_gram266_run8_eq : (box36647_6_gram266_run0.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a5a32185a64276317686a561756372506260524051327085a67496957686a576a521a5a1755062a7526052)) = box36647_6_gram266_run8 := by decide +kernel

private def box36647_6_gram266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram266_run8.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a5a32185a64276317686a561756372506260524051327085a67496))).map Grid.toRows)
private def box36647_6_gram266_run16 : Option (Grid 11) := box36647_6_gram266_run16Rows.map Grid.ofRows
private theorem box36647_6_gram266_run16_eq : (box36647_6_gram266_run8.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a5a32185a64276317686a561756372506260524051327085a67496)) = box36647_6_gram266_run16 := by decide +kernel

private def box36647_6_gram266_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram266_run16.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a5a32185a64276317686a5))).map Grid.toRows)
private def box36647_6_gram266_run24 : Option (Grid 11) := box36647_6_gram266_run24Rows.map Grid.ofRows
private theorem box36647_6_gram266_run24_eq : (box36647_6_gram266_run16.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a5a32185a64276317686a5)) = box36647_6_gram266_run24 := by decide +kernel

private def box36647_6_gram266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram266_run24.bind (run row36647Orientation.signs 3 0x85a686a585a6))).map Grid.toRows)
private def box36647_6_gram266_run32 : Option (Grid 11) := box36647_6_gram266_run32Rows.map Grid.ofRows
private theorem box36647_6_gram266_run32_eq : (box36647_6_gram266_run24.bind (run row36647Orientation.signs 3 0x85a686a585a6)) = box36647_6_gram266_run32 := by decide +kernel

private theorem box36647_6_gram266_run : box36647_6_gram258_right.bind (run row36647Orientation.signs 35 0x85a686a585a686a585a686a5a32185a64276317686a561756372506260524051327085a67496957686a576a521a5a1755062a7526052704185a682a67496a7657465a2657165) = box36647_6_gram266_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x85a686a585a686a585a686a5a32185a64276317686a561756372506260524051327085a67496957686a576a521a5a1755062a7526052704185a682a67496a7657465a2657165 box36647_6_gram266_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x85a686a585a686a585a686a5a32185a64276317686a561756372506260524051327085a67496957686a576a521a5a1755062a7526052 box36647_6_gram266_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x85a686a585a686a585a686a5a32185a64276317686a561756372506260524051327085a67496 box36647_6_gram266_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x85a686a585a686a585a686a5a32185a64276317686a5 box36647_6_gram266_run24_eq (box36647_6_gram266_run32_eq))))

private def box36647_6_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram266_run32 0 0 4 5 (6431044800242) false).map Grid.toRows)
private def box36647_6_gram266_left : Option (Grid 11) := box36647_6_gram266_leftRows.map Grid.ofRows
private theorem box36647_6_gram266_left_eq : splitChild? row36647Orientation.signs box36647_6_gram266_run32 0 0 4 5 (6431044800242) false = box36647_6_gram266_left := by decide +kernel

private def box36647_6_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram266_run32 0 0 4 5 (6431044800242) true).map Grid.toRows)
private def box36647_6_gram266_right : Option (Grid 11) := box36647_6_gram266_rightRows.map Grid.ofRows
private theorem box36647_6_gram266_right_eq : splitChild? row36647Orientation.signs box36647_6_gram266_run32 0 0 4 5 (6431044800242) true = box36647_6_gram266_right := by decide +kernel

private def box36647_6_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram266_left.bind (run row36647Orientation.signs 8 0xa982821092a881a6925480544051821082a9809542656194a9649564985491548154905450626052a45140515041))).map Grid.toRows)
private def box36647_6_gram267_run0 : Option (Grid 11) := box36647_6_gram267_run0Rows.map Grid.ofRows
private theorem box36647_6_gram267_run0_eq : (box36647_6_gram266_left.bind (run row36647Orientation.signs 8 0xa982821092a881a6925480544051821082a9809542656194a9649564985491548154905450626052a45140515041)) = box36647_6_gram267_run0 := by decide +kernel

private def box36647_6_gram267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram267_run0.bind (run row36647Orientation.signs 8 0xa982821092a881a6925480544051821082a9809542656194a96495649854))).map Grid.toRows)
private def box36647_6_gram267_run8 : Option (Grid 11) := box36647_6_gram267_run8Rows.map Grid.ofRows
private theorem box36647_6_gram267_run8_eq : (box36647_6_gram267_run0.bind (run row36647Orientation.signs 8 0xa982821092a881a6925480544051821082a9809542656194a96495649854)) = box36647_6_gram267_run8 := by decide +kernel

private def box36647_6_gram267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram267_run8.bind (run row36647Orientation.signs 7 0xa982821092a881a6925480544051))).map Grid.toRows)
private def box36647_6_gram267_run16 : Option (Grid 11) := box36647_6_gram267_run16Rows.map Grid.ofRows
private theorem box36647_6_gram267_run16_eq : (box36647_6_gram267_run8.bind (run row36647Orientation.signs 7 0xa982821092a881a6925480544051)) = box36647_6_gram267_run16 := by decide +kernel

private theorem box36647_6_gram267_run : box36647_6_gram266_left.bind (run row36647Orientation.signs 23 0xa982821092a881a6925480544051821082a9809542656194a9649564985491548154905450626052a45140515041) = box36647_6_gram267_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0xa982821092a881a6925480544051821082a9809542656194a9649564985491548154905450626052a45140515041 box36647_6_gram267_run0_eq (run_from_eq row36647Orientation.signs 8 7 0xa982821092a881a6925480544051821082a9809542656194a96495649854 box36647_6_gram267_run8_eq (box36647_6_gram267_run16_eq))

def box36647_6_gram267 : Tree 11 := .close 23 0xa982821092a881a6925480544051821082a9809542656194a9649564985491548154905450626052a45140515041
private theorem box36647_6_gram267_checked : box36647_6_gram267.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram266_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram267_run (by decide +kernel)

private def box36647_6_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram266_right.bind (run row36647Orientation.signs 8 0xa210a083a34243a88054a342a32143a8429631768095a475619495649854925491549054a0625062605242515041))).map Grid.toRows)
private def box36647_6_gram268_run0 : Option (Grid 11) := box36647_6_gram268_run0Rows.map Grid.ofRows
private theorem box36647_6_gram268_run0_eq : (box36647_6_gram266_right.bind (run row36647Orientation.signs 8 0xa210a083a34243a88054a342a32143a8429631768095a475619495649854925491549054a0625062605242515041)) = box36647_6_gram268_run0 := by decide +kernel

private def box36647_6_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram268_run0.bind (run row36647Orientation.signs 8 0xa210a083a34243a88054a342a32143a8429631768095a475619495649854))).map Grid.toRows)
private def box36647_6_gram268_run8 : Option (Grid 11) := box36647_6_gram268_run8Rows.map Grid.ofRows
private theorem box36647_6_gram268_run8_eq : (box36647_6_gram268_run0.bind (run row36647Orientation.signs 8 0xa210a083a34243a88054a342a32143a8429631768095a475619495649854)) = box36647_6_gram268_run8 := by decide +kernel

private def box36647_6_gram268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram268_run8.bind (run row36647Orientation.signs 7 0xa210a083a34243a88054a342a321))).map Grid.toRows)
private def box36647_6_gram268_run16 : Option (Grid 11) := box36647_6_gram268_run16Rows.map Grid.ofRows
private theorem box36647_6_gram268_run16_eq : (box36647_6_gram268_run8.bind (run row36647Orientation.signs 7 0xa210a083a34243a88054a342a321)) = box36647_6_gram268_run16 := by decide +kernel

private theorem box36647_6_gram268_run : box36647_6_gram266_right.bind (run row36647Orientation.signs 23 0xa210a083a34243a88054a342a32143a8429631768095a475619495649854925491549054a0625062605242515041) = box36647_6_gram268_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0xa210a083a34243a88054a342a32143a8429631768095a475619495649854925491549054a0625062605242515041 box36647_6_gram268_run0_eq (run_from_eq row36647Orientation.signs 8 7 0xa210a083a34243a88054a342a32143a8429631768095a475619495649854 box36647_6_gram268_run8_eq (box36647_6_gram268_run16_eq))

def box36647_6_gram268 : Tree 11 := .close 23 0xa210a083a34243a88054a342a32143a8429631768095a475619495649854925491549054a0625062605242515041
private theorem box36647_6_gram268_checked : box36647_6_gram268.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram266_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram268_run (by decide +kernel)

def box36647_6_gram266 : Tree 11 := .split 35 0x85a686a585a686a585a686a5a32185a64276317686a561756372506260524051327085a67496957686a576a521a5a1755062a7526052704185a682a67496a7657465a2657165 4 5 (6431044800242) box36647_6_gram267 box36647_6_gram268
private theorem box36647_6_gram266_checked : box36647_6_gram266.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram258_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram266_run box36647_6_gram266_left_eq box36647_6_gram266_right_eq box36647_6_gram267_checked box36647_6_gram268_checked

def box36647_6_gram258 : Tree 11 := .split 3 0x429686946194 5 6 (184507073086180) box36647_6_gram259 box36647_6_gram266
private theorem box36647_6_gram258_checked : box36647_6_gram258.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram257_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram258_run box36647_6_gram258_left_eq box36647_6_gram258_right_eq box36647_6_gram259_checked box36647_6_gram266_checked

private def box36647_6_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram257_right.bind (run row36647Orientation.signs 2 0x42a6a465))).map Grid.toRows)
private def box36647_6_gram269_run0 : Option (Grid 11) := box36647_6_gram269_run0Rows.map Grid.ofRows
private theorem box36647_6_gram269_run0_eq : (box36647_6_gram257_right.bind (run row36647Orientation.signs 2 0x42a6a465)) = box36647_6_gram269_run0 := by decide +kernel

private theorem box36647_6_gram269_run : box36647_6_gram257_right.bind (run row36647Orientation.signs 2 0x42a6a465) = box36647_6_gram269_run0 :=
  box36647_6_gram269_run0_eq

private def box36647_6_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram269_run0 0 0 4 6 (-159067640473905) false).map Grid.toRows)
private def box36647_6_gram269_left : Option (Grid 11) := box36647_6_gram269_leftRows.map Grid.ofRows
private theorem box36647_6_gram269_left_eq : splitChild? row36647Orientation.signs box36647_6_gram269_run0 0 0 4 6 (-159067640473905) false = box36647_6_gram269_left := by decide +kernel

private def box36647_6_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram269_run0 0 0 4 6 (-159067640473905) true).map Grid.toRows)
private def box36647_6_gram269_right : Option (Grid 11) := box36647_6_gram269_rightRows.map Grid.ofRows
private theorem box36647_6_gram269_right_eq : splitChild? row36647Orientation.signs box36647_6_gram269_run0 0 0 4 6 (-159067640473905) true = box36647_6_gram269_right := by decide +kernel

private def box36647_6_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram269_left.bind (run row36647Orientation.signs 3 0x869498649564))).map Grid.toRows)
private def box36647_6_gram270_run0 : Option (Grid 11) := box36647_6_gram270_run0Rows.map Grid.ofRows
private theorem box36647_6_gram270_run0_eq : (box36647_6_gram269_left.bind (run row36647Orientation.signs 3 0x869498649564)) = box36647_6_gram270_run0 := by decide +kernel

private theorem box36647_6_gram270_run : box36647_6_gram269_left.bind (run row36647Orientation.signs 3 0x869498649564) = box36647_6_gram270_run0 :=
  box36647_6_gram270_run0_eq

private def box36647_6_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram270_run0 0 0 5 6 (184507073086180) false).map Grid.toRows)
private def box36647_6_gram270_left : Option (Grid 11) := box36647_6_gram270_leftRows.map Grid.ofRows
private theorem box36647_6_gram270_left_eq : splitChild? row36647Orientation.signs box36647_6_gram270_run0 0 0 5 6 (184507073086180) false = box36647_6_gram270_left := by decide +kernel

private def box36647_6_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram270_run0 0 0 5 6 (184507073086180) true).map Grid.toRows)
private def box36647_6_gram270_right : Option (Grid 11) := box36647_6_gram270_rightRows.map Grid.ofRows
private theorem box36647_6_gram270_right_eq : splitChild? row36647Orientation.signs box36647_6_gram270_run0 0 0 5 6 (184507073086180) true = box36647_6_gram270_right := by decide +kernel

private def box36647_6_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram270_left.bind (run row36647Orientation.signs 8 0x63725062605285a976a586a4a9649854a75243a885a682a621a5a465a265))).map Grid.toRows)
private def box36647_6_gram271_run0 : Option (Grid 11) := box36647_6_gram271_run0Rows.map Grid.ofRows
private theorem box36647_6_gram271_run0_eq : (box36647_6_gram270_left.bind (run row36647Orientation.signs 8 0x63725062605285a976a586a4a9649854a75243a885a682a621a5a465a265)) = box36647_6_gram271_run0 := by decide +kernel

private def box36647_6_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram271_run0.bind (run row36647Orientation.signs 7 0x63725062605285a976a586a4a964))).map Grid.toRows)
private def box36647_6_gram271_run8 : Option (Grid 11) := box36647_6_gram271_run8Rows.map Grid.ofRows
private theorem box36647_6_gram271_run8_eq : (box36647_6_gram271_run0.bind (run row36647Orientation.signs 7 0x63725062605285a976a586a4a964)) = box36647_6_gram271_run8 := by decide +kernel

private theorem box36647_6_gram271_run : box36647_6_gram270_left.bind (run row36647Orientation.signs 15 0x63725062605285a976a586a4a9649854a75243a885a682a621a5a465a265) = box36647_6_gram271_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x63725062605285a976a586a4a9649854a75243a885a682a621a5a465a265 box36647_6_gram271_run0_eq (box36647_6_gram271_run8_eq)

private def box36647_6_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram271_run8 0 0 4 5 (6431044800242) false).map Grid.toRows)
private def box36647_6_gram271_left : Option (Grid 11) := box36647_6_gram271_leftRows.map Grid.ofRows
private theorem box36647_6_gram271_left_eq : splitChild? row36647Orientation.signs box36647_6_gram271_run8 0 0 4 5 (6431044800242) false = box36647_6_gram271_left := by decide +kernel

private def box36647_6_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram271_run8 0 0 4 5 (6431044800242) true).map Grid.toRows)
private def box36647_6_gram271_right : Option (Grid 11) := box36647_6_gram271_rightRows.map Grid.ofRows
private theorem box36647_6_gram271_right_eq : splitChild? row36647Orientation.signs box36647_6_gram271_run8 0 0 4 5 (6431044800242) true = box36647_6_gram271_right := by decide +kernel

private def box36647_6_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram271_left.bind (run row36647Orientation.signs 8 0x823082a992a6a984a964985480545062405232a13270316085a93176a4654265806561946384956486549154715461547054605274515041))).map Grid.toRows)
private def box36647_6_gram272_run0 : Option (Grid 11) := box36647_6_gram272_run0Rows.map Grid.ofRows
private theorem box36647_6_gram272_run0_eq : (box36647_6_gram271_left.bind (run row36647Orientation.signs 8 0x823082a992a6a984a964985480545062405232a13270316085a93176a4654265806561946384956486549154715461547054605274515041)) = box36647_6_gram272_run0 := by decide +kernel

private def box36647_6_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram272_run0.bind (run row36647Orientation.signs 8 0x823082a992a6a984a964985480545062405232a13270316085a93176a46542658065619463849564))).map Grid.toRows)
private def box36647_6_gram272_run8 : Option (Grid 11) := box36647_6_gram272_run8Rows.map Grid.ofRows
private theorem box36647_6_gram272_run8_eq : (box36647_6_gram272_run0.bind (run row36647Orientation.signs 8 0x823082a992a6a984a964985480545062405232a13270316085a93176a46542658065619463849564)) = box36647_6_gram272_run8 := by decide +kernel

private def box36647_6_gram272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram272_run8.bind (run row36647Orientation.signs 8 0x823082a992a6a984a964985480545062405232a132703160))).map Grid.toRows)
private def box36647_6_gram272_run16 : Option (Grid 11) := box36647_6_gram272_run16Rows.map Grid.ofRows
private theorem box36647_6_gram272_run16_eq : (box36647_6_gram272_run8.bind (run row36647Orientation.signs 8 0x823082a992a6a984a964985480545062405232a132703160)) = box36647_6_gram272_run16 := by decide +kernel

private def box36647_6_gram272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram272_run16.bind (run row36647Orientation.signs 4 0x823082a992a6a984))).map Grid.toRows)
private def box36647_6_gram272_run24 : Option (Grid 11) := box36647_6_gram272_run24Rows.map Grid.ofRows
private theorem box36647_6_gram272_run24_eq : (box36647_6_gram272_run16.bind (run row36647Orientation.signs 4 0x823082a992a6a984)) = box36647_6_gram272_run24 := by decide +kernel

private theorem box36647_6_gram272_run : box36647_6_gram271_left.bind (run row36647Orientation.signs 28 0x823082a992a6a984a964985480545062405232a13270316085a93176a4654265806561946384956486549154715461547054605274515041) = box36647_6_gram272_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x823082a992a6a984a964985480545062405232a13270316085a93176a4654265806561946384956486549154715461547054605274515041 box36647_6_gram272_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x823082a992a6a984a964985480545062405232a13270316085a93176a46542658065619463849564 box36647_6_gram272_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x823082a992a6a984a964985480545062405232a132703160 box36647_6_gram272_run16_eq (box36647_6_gram272_run24_eq)))

def box36647_6_gram272 : Tree 11 := .close 28 0x823082a992a6a984a964985480545062405232a13270316085a93176a4654265806561946384956486549154715461547054605274515041
private theorem box36647_6_gram272_checked : box36647_6_gram272.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram271_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram272_run (by decide +kernel)

private def box36647_6_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram271_right.bind (run row36647Orientation.signs 8 0xa210a09890548054a083a34240515021321043a82154a3213120321080952165619498549154312085a9426521656194956491549054a0625062605242515041))).map Grid.toRows)
private def box36647_6_gram273_run0 : Option (Grid 11) := box36647_6_gram273_run0Rows.map Grid.ofRows
private theorem box36647_6_gram273_run0_eq : (box36647_6_gram271_right.bind (run row36647Orientation.signs 8 0xa210a09890548054a083a34240515021321043a82154a3213120321080952165619498549154312085a9426521656194956491549054a0625062605242515041)) = box36647_6_gram273_run0 := by decide +kernel

private def box36647_6_gram273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram273_run0.bind (run row36647Orientation.signs 8 0xa210a09890548054a083a34240515021321043a82154a3213120321080952165619498549154312085a9426521656194))).map Grid.toRows)
private def box36647_6_gram273_run8 : Option (Grid 11) := box36647_6_gram273_run8Rows.map Grid.ofRows
private theorem box36647_6_gram273_run8_eq : (box36647_6_gram273_run0.bind (run row36647Orientation.signs 8 0xa210a09890548054a083a34240515021321043a82154a3213120321080952165619498549154312085a9426521656194)) = box36647_6_gram273_run8 := by decide +kernel

private def box36647_6_gram273_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram273_run8.bind (run row36647Orientation.signs 8 0xa210a09890548054a083a34240515021321043a82154a3213120321080952165))).map Grid.toRows)
private def box36647_6_gram273_run16 : Option (Grid 11) := box36647_6_gram273_run16Rows.map Grid.ofRows
private theorem box36647_6_gram273_run16_eq : (box36647_6_gram273_run8.bind (run row36647Orientation.signs 8 0xa210a09890548054a083a34240515021321043a82154a3213120321080952165)) = box36647_6_gram273_run16 := by decide +kernel

private def box36647_6_gram273_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram273_run16.bind (run row36647Orientation.signs 8 0xa210a09890548054a083a34240515021))).map Grid.toRows)
private def box36647_6_gram273_run24 : Option (Grid 11) := box36647_6_gram273_run24Rows.map Grid.ofRows
private theorem box36647_6_gram273_run24_eq : (box36647_6_gram273_run16.bind (run row36647Orientation.signs 8 0xa210a09890548054a083a34240515021)) = box36647_6_gram273_run24 := by decide +kernel

private theorem box36647_6_gram273_run : box36647_6_gram271_right.bind (run row36647Orientation.signs 32 0xa210a09890548054a083a34240515021321043a82154a3213120321080952165619498549154312085a9426521656194956491549054a0625062605242515041) = box36647_6_gram273_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0xa210a09890548054a083a34240515021321043a82154a3213120321080952165619498549154312085a9426521656194956491549054a0625062605242515041 box36647_6_gram273_run0_eq (run_from_eq row36647Orientation.signs 8 16 0xa210a09890548054a083a34240515021321043a82154a3213120321080952165619498549154312085a9426521656194 box36647_6_gram273_run8_eq (run_from_eq row36647Orientation.signs 8 8 0xa210a09890548054a083a34240515021321043a82154a3213120321080952165 box36647_6_gram273_run16_eq (box36647_6_gram273_run24_eq)))

def box36647_6_gram273 : Tree 11 := .close 32 0xa210a09890548054a083a34240515021321043a82154a3213120321080952165619498549154312085a9426521656194956491549054a0625062605242515041
private theorem box36647_6_gram273_checked : box36647_6_gram273.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram271_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram273_run (by decide +kernel)

def box36647_6_gram271 : Tree 11 := .split 15 0x63725062605285a976a586a4a9649854a75243a885a682a621a5a465a265 4 5 (6431044800242) box36647_6_gram272 box36647_6_gram273
private theorem box36647_6_gram271_checked : box36647_6_gram271.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram270_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram271_run box36647_6_gram271_left_eq box36647_6_gram271_right_eq box36647_6_gram272_checked box36647_6_gram273_checked

private def box36647_6_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram270_right.bind (run row36647Orientation.signs 8 0x85a9a964985485a682a6a465a2659564))).map Grid.toRows)
private def box36647_6_gram274_run0 : Option (Grid 11) := box36647_6_gram274_run0Rows.map Grid.ofRows
private theorem box36647_6_gram274_run0_eq : (box36647_6_gram270_right.bind (run row36647Orientation.signs 8 0x85a9a964985485a682a6a465a2659564)) = box36647_6_gram274_run0 := by decide +kernel

private theorem box36647_6_gram274_run : box36647_6_gram270_right.bind (run row36647Orientation.signs 8 0x85a9a964985485a682a6a465a2659564) = box36647_6_gram274_run0 :=
  box36647_6_gram274_run0_eq

private def box36647_6_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram274_run0 0 0 4 5 (6431044800242) false).map Grid.toRows)
private def box36647_6_gram274_left : Option (Grid 11) := box36647_6_gram274_leftRows.map Grid.ofRows
private theorem box36647_6_gram274_left_eq : splitChild? row36647Orientation.signs box36647_6_gram274_run0 0 0 4 5 (6431044800242) false = box36647_6_gram274_left := by decide +kernel

private def box36647_6_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram274_run0 0 0 4 5 (6431044800242) true).map Grid.toRows)
private def box36647_6_gram274_right : Option (Grid 11) := box36647_6_gram274_rightRows.map Grid.ofRows
private theorem box36647_6_gram274_right_eq : splitChild? row36647Orientation.signs box36647_6_gram274_run0 0 0 4 5 (6431044800242) true = box36647_6_gram274_right := by decide +kernel

private def box36647_6_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram274_left.bind (run row36647Orientation.signs 8 0x84a2a4828210421082a921a58095426595649854815490545062605240515041))).map Grid.toRows)
private def box36647_6_gram275_run0 : Option (Grid 11) := box36647_6_gram275_run0Rows.map Grid.ofRows
private theorem box36647_6_gram275_run0_eq : (box36647_6_gram274_left.bind (run row36647Orientation.signs 8 0x84a2a4828210421082a921a58095426595649854815490545062605240515041)) = box36647_6_gram275_run0 := by decide +kernel

private def box36647_6_gram275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram275_run0.bind (run row36647Orientation.signs 8 0x84a2a4828210421082a921a580954265))).map Grid.toRows)
private def box36647_6_gram275_run8 : Option (Grid 11) := box36647_6_gram275_run8Rows.map Grid.ofRows
private theorem box36647_6_gram275_run8_eq : (box36647_6_gram275_run0.bind (run row36647Orientation.signs 8 0x84a2a4828210421082a921a580954265)) = box36647_6_gram275_run8 := by decide +kernel

private theorem box36647_6_gram275_run : box36647_6_gram274_left.bind (run row36647Orientation.signs 16 0x84a2a4828210421082a921a58095426595649854815490545062605240515041) = box36647_6_gram275_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x84a2a4828210421082a921a58095426595649854815490545062605240515041 box36647_6_gram275_run0_eq (box36647_6_gram275_run8_eq)

def box36647_6_gram275 : Tree 11 := .close 16 0x84a2a4828210421082a921a58095426595649854815490545062605240515041
private theorem box36647_6_gram275_checked : box36647_6_gram275.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram274_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram275_run (by decide +kernel)

private def box36647_6_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram274_right.bind (run row36647Orientation.signs 8 0x1052504240818120821082a942968195809598549254915450626052905185a9429695649854925491545062605242515041))).map Grid.toRows)
private def box36647_6_gram276_run0 : Option (Grid 11) := box36647_6_gram276_run0Rows.map Grid.ofRows
private theorem box36647_6_gram276_run0_eq : (box36647_6_gram274_right.bind (run row36647Orientation.signs 8 0x1052504240818120821082a942968195809598549254915450626052905185a9429695649854925491545062605242515041)) = box36647_6_gram276_run0 := by decide +kernel

private def box36647_6_gram276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram276_run0.bind (run row36647Orientation.signs 8 0x1052504240818120821082a942968195809598549254915450626052905185a94296))).map Grid.toRows)
private def box36647_6_gram276_run8 : Option (Grid 11) := box36647_6_gram276_run8Rows.map Grid.ofRows
private theorem box36647_6_gram276_run8_eq : (box36647_6_gram276_run0.bind (run row36647Orientation.signs 8 0x1052504240818120821082a942968195809598549254915450626052905185a94296)) = box36647_6_gram276_run8 := by decide +kernel

private def box36647_6_gram276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram276_run8.bind (run row36647Orientation.signs 8 0x1052504240818120821082a9429681958095))).map Grid.toRows)
private def box36647_6_gram276_run16 : Option (Grid 11) := box36647_6_gram276_run16Rows.map Grid.ofRows
private theorem box36647_6_gram276_run16_eq : (box36647_6_gram276_run8.bind (run row36647Orientation.signs 8 0x1052504240818120821082a9429681958095)) = box36647_6_gram276_run16 := by decide +kernel

private def box36647_6_gram276_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram276_run16.bind (run row36647Orientation.signs 1 0x1052))).map Grid.toRows)
private def box36647_6_gram276_run24 : Option (Grid 11) := box36647_6_gram276_run24Rows.map Grid.ofRows
private theorem box36647_6_gram276_run24_eq : (box36647_6_gram276_run16.bind (run row36647Orientation.signs 1 0x1052)) = box36647_6_gram276_run24 := by decide +kernel

private theorem box36647_6_gram276_run : box36647_6_gram274_right.bind (run row36647Orientation.signs 25 0x1052504240818120821082a942968195809598549254915450626052905185a9429695649854925491545062605242515041) = box36647_6_gram276_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x1052504240818120821082a942968195809598549254915450626052905185a9429695649854925491545062605242515041 box36647_6_gram276_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x1052504240818120821082a942968195809598549254915450626052905185a94296 box36647_6_gram276_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x1052504240818120821082a9429681958095 box36647_6_gram276_run16_eq (box36647_6_gram276_run24_eq)))

def box36647_6_gram276 : Tree 11 := .close 25 0x1052504240818120821082a942968195809598549254915450626052905185a9429695649854925491545062605242515041
private theorem box36647_6_gram276_checked : box36647_6_gram276.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram274_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram276_run (by decide +kernel)

def box36647_6_gram274 : Tree 11 := .split 8 0x85a9a964985485a682a6a465a2659564 4 5 (6431044800242) box36647_6_gram275 box36647_6_gram276
private theorem box36647_6_gram274_checked : box36647_6_gram274.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram270_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram274_run box36647_6_gram274_left_eq box36647_6_gram274_right_eq box36647_6_gram275_checked box36647_6_gram276_checked

def box36647_6_gram270 : Tree 11 := .split 3 0x869498649564 5 6 (184507073086180) box36647_6_gram271 box36647_6_gram274
private theorem box36647_6_gram270_checked : box36647_6_gram270.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram269_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram270_run box36647_6_gram270_left_eq box36647_6_gram270_right_eq box36647_6_gram271_checked box36647_6_gram274_checked

private def box36647_6_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram269_right.bind (run row36647Orientation.signs 1 0x9864))).map Grid.toRows)
private def box36647_6_gram277_run0 : Option (Grid 11) := box36647_6_gram277_run0Rows.map Grid.ofRows
private theorem box36647_6_gram277_run0_eq : (box36647_6_gram269_right.bind (run row36647Orientation.signs 1 0x9864)) = box36647_6_gram277_run0 := by decide +kernel

private theorem box36647_6_gram277_run : box36647_6_gram269_right.bind (run row36647Orientation.signs 1 0x9864) = box36647_6_gram277_run0 :=
  box36647_6_gram277_run0_eq

private def box36647_6_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram277_run0 0 0 5 6 (184507073086180) false).map Grid.toRows)
private def box36647_6_gram277_left : Option (Grid 11) := box36647_6_gram277_leftRows.map Grid.ofRows
private theorem box36647_6_gram277_left_eq : splitChild? row36647Orientation.signs box36647_6_gram277_run0 0 0 5 6 (184507073086180) false = box36647_6_gram277_left := by decide +kernel

private def box36647_6_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram277_run0 0 0 5 6 (184507073086180) true).map Grid.toRows)
private def box36647_6_gram277_right : Option (Grid 11) := box36647_6_gram277_rightRows.map Grid.ofRows
private theorem box36647_6_gram277_right_eq : splitChild? row36647Orientation.signs box36647_6_gram277_run0 0 0 5 6 (184507073086180) true = box36647_6_gram277_right := by decide +kernel

private def box36647_6_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram277_left.bind (run row36647Orientation.signs 5 0x85a686a4a964a4654265))).map Grid.toRows)
private def box36647_6_gram278_run0 : Option (Grid 11) := box36647_6_gram278_run0Rows.map Grid.ofRows
private theorem box36647_6_gram278_run0_eq : (box36647_6_gram277_left.bind (run row36647Orientation.signs 5 0x85a686a4a964a4654265)) = box36647_6_gram278_run0 := by decide +kernel

private theorem box36647_6_gram278_run : box36647_6_gram277_left.bind (run row36647Orientation.signs 5 0x85a686a4a964a4654265) = box36647_6_gram278_run0 :=
  box36647_6_gram278_run0_eq

private def box36647_6_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram278_run0 0 0 4 5 (6431044800242) false).map Grid.toRows)
private def box36647_6_gram278_left : Option (Grid 11) := box36647_6_gram278_leftRows.map Grid.ofRows
private theorem box36647_6_gram278_left_eq : splitChild? row36647Orientation.signs box36647_6_gram278_run0 0 0 4 5 (6431044800242) false = box36647_6_gram278_left := by decide +kernel

private def box36647_6_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram278_run0 0 0 4 5 (6431044800242) true).map Grid.toRows)
private def box36647_6_gram278_right : Option (Grid 11) := box36647_6_gram278_rightRows.map Grid.ofRows
private theorem box36647_6_gram278_right_eq : splitChild? row36647Orientation.signs box36647_6_gram278_run0 0 0 4 5 (6431044800242) true = box36647_6_gram278_right := by decide +kernel

private def box36647_6_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram278_left.bind (run row36647Orientation.signs 8 0x908660a59085a06586a4a0845084985490548054605240525042421085a98095a46542659564985421549054405242515041))).map Grid.toRows)
private def box36647_6_gram279_run0 : Option (Grid 11) := box36647_6_gram279_run0Rows.map Grid.ofRows
private theorem box36647_6_gram279_run0_eq : (box36647_6_gram278_left.bind (run row36647Orientation.signs 8 0x908660a59085a06586a4a0845084985490548054605240525042421085a98095a46542659564985421549054405242515041)) = box36647_6_gram279_run0 := by decide +kernel

private def box36647_6_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram279_run0.bind (run row36647Orientation.signs 8 0x908660a59085a06586a4a0845084985490548054605240525042421085a98095a465))).map Grid.toRows)
private def box36647_6_gram279_run8 : Option (Grid 11) := box36647_6_gram279_run8Rows.map Grid.ofRows
private theorem box36647_6_gram279_run8_eq : (box36647_6_gram279_run0.bind (run row36647Orientation.signs 8 0x908660a59085a06586a4a0845084985490548054605240525042421085a98095a465)) = box36647_6_gram279_run8 := by decide +kernel

private def box36647_6_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram279_run8.bind (run row36647Orientation.signs 8 0x908660a59085a06586a4a084508498549054))).map Grid.toRows)
private def box36647_6_gram279_run16 : Option (Grid 11) := box36647_6_gram279_run16Rows.map Grid.ofRows
private theorem box36647_6_gram279_run16_eq : (box36647_6_gram279_run8.bind (run row36647Orientation.signs 8 0x908660a59085a06586a4a084508498549054)) = box36647_6_gram279_run16 := by decide +kernel

private def box36647_6_gram279_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram279_run16.bind (run row36647Orientation.signs 1 0x9086))).map Grid.toRows)
private def box36647_6_gram279_run24 : Option (Grid 11) := box36647_6_gram279_run24Rows.map Grid.ofRows
private theorem box36647_6_gram279_run24_eq : (box36647_6_gram279_run16.bind (run row36647Orientation.signs 1 0x9086)) = box36647_6_gram279_run24 := by decide +kernel

private theorem box36647_6_gram279_run : box36647_6_gram278_left.bind (run row36647Orientation.signs 25 0x908660a59085a06586a4a0845084985490548054605240525042421085a98095a46542659564985421549054405242515041) = box36647_6_gram279_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x908660a59085a06586a4a0845084985490548054605240525042421085a98095a46542659564985421549054405242515041 box36647_6_gram279_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x908660a59085a06586a4a0845084985490548054605240525042421085a98095a465 box36647_6_gram279_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x908660a59085a06586a4a084508498549054 box36647_6_gram279_run16_eq (box36647_6_gram279_run24_eq)))

def box36647_6_gram279 : Tree 11 := .close 25 0x908660a59085a06586a4a0845084985490548054605240525042421085a98095a46542659564985421549054405242515041
private theorem box36647_6_gram279_checked : box36647_6_gram279.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram278_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram279_run (by decide +kernel)

private def box36647_6_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram278_right.bind (run row36647Orientation.signs 2 0x52644251))).map Grid.toRows)
private def box36647_6_gram280_run0 : Option (Grid 11) := box36647_6_gram280_run0Rows.map Grid.ofRows
private theorem box36647_6_gram280_run0_eq : (box36647_6_gram278_right.bind (run row36647Orientation.signs 2 0x52644251)) = box36647_6_gram280_run0 := by decide +kernel

private theorem box36647_6_gram280_run : box36647_6_gram278_right.bind (run row36647Orientation.signs 2 0x52644251) = box36647_6_gram280_run0 :=
  box36647_6_gram280_run0_eq

def box36647_6_gram280 : Tree 11 := .close 2 0x52644251
private theorem box36647_6_gram280_checked : box36647_6_gram280.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram278_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram280_run (by decide +kernel)

def box36647_6_gram278 : Tree 11 := .split 5 0x85a686a4a964a4654265 4 5 (6431044800242) box36647_6_gram279 box36647_6_gram280
private theorem box36647_6_gram278_checked : box36647_6_gram278.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram277_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram278_run box36647_6_gram278_left_eq box36647_6_gram278_right_eq box36647_6_gram279_checked box36647_6_gram280_checked

private def box36647_6_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram277_right.bind (run row36647Orientation.signs 8 0x85a98095985463726152905185a985a676a521a586a4a964a75282a67495a765a465a26542659564))).map Grid.toRows)
private def box36647_6_gram281_run0 : Option (Grid 11) := box36647_6_gram281_run0Rows.map Grid.ofRows
private theorem box36647_6_gram281_run0_eq : (box36647_6_gram277_right.bind (run row36647Orientation.signs 8 0x85a98095985463726152905185a985a676a521a586a4a964a75282a67495a765a465a26542659564)) = box36647_6_gram281_run0 := by decide +kernel

private def box36647_6_gram281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram281_run0.bind (run row36647Orientation.signs 8 0x85a98095985463726152905185a985a676a521a586a4a964))).map Grid.toRows)
private def box36647_6_gram281_run8 : Option (Grid 11) := box36647_6_gram281_run8Rows.map Grid.ofRows
private theorem box36647_6_gram281_run8_eq : (box36647_6_gram281_run0.bind (run row36647Orientation.signs 8 0x85a98095985463726152905185a985a676a521a586a4a964)) = box36647_6_gram281_run8 := by decide +kernel

private def box36647_6_gram281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram281_run8.bind (run row36647Orientation.signs 4 0x85a9809598546372))).map Grid.toRows)
private def box36647_6_gram281_run16 : Option (Grid 11) := box36647_6_gram281_run16Rows.map Grid.ofRows
private theorem box36647_6_gram281_run16_eq : (box36647_6_gram281_run8.bind (run row36647Orientation.signs 4 0x85a9809598546372)) = box36647_6_gram281_run16 := by decide +kernel

private theorem box36647_6_gram281_run : box36647_6_gram277_right.bind (run row36647Orientation.signs 20 0x85a98095985463726152905185a985a676a521a586a4a964a75282a67495a765a465a26542659564) = box36647_6_gram281_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x85a98095985463726152905185a985a676a521a586a4a964a75282a67495a765a465a26542659564 box36647_6_gram281_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x85a98095985463726152905185a985a676a521a586a4a964 box36647_6_gram281_run8_eq (box36647_6_gram281_run16_eq))

private def box36647_6_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram281_run16 0 0 4 5 (6431044800242) false).map Grid.toRows)
private def box36647_6_gram281_left : Option (Grid 11) := box36647_6_gram281_leftRows.map Grid.ofRows
private theorem box36647_6_gram281_left_eq : splitChild? row36647Orientation.signs box36647_6_gram281_run16 0 0 4 5 (6431044800242) false = box36647_6_gram281_left := by decide +kernel

private def box36647_6_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram281_run16 0 0 4 5 (6431044800242) true).map Grid.toRows)
private def box36647_6_gram281_right : Option (Grid 11) := box36647_6_gram281_rightRows.map Grid.ofRows
private theorem box36647_6_gram281_right_eq : splitChild? row36647Orientation.signs box36647_6_gram281_run16 0 0 4 5 (6431044800242) true = box36647_6_gram281_right := by decide +kernel

private def box36647_6_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram281_left.bind (run row36647Orientation.signs 8 0x84a2a4828210421082a98095426595649854815490545062605240515041))).map Grid.toRows)
private def box36647_6_gram282_run0 : Option (Grid 11) := box36647_6_gram282_run0Rows.map Grid.ofRows
private theorem box36647_6_gram282_run0_eq : (box36647_6_gram281_left.bind (run row36647Orientation.signs 8 0x84a2a4828210421082a98095426595649854815490545062605240515041)) = box36647_6_gram282_run0 := by decide +kernel

private def box36647_6_gram282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram282_run0.bind (run row36647Orientation.signs 7 0x84a2a4828210421082a980954265))).map Grid.toRows)
private def box36647_6_gram282_run8 : Option (Grid 11) := box36647_6_gram282_run8Rows.map Grid.ofRows
private theorem box36647_6_gram282_run8_eq : (box36647_6_gram282_run0.bind (run row36647Orientation.signs 7 0x84a2a4828210421082a980954265)) = box36647_6_gram282_run8 := by decide +kernel

private theorem box36647_6_gram282_run : box36647_6_gram281_left.bind (run row36647Orientation.signs 15 0x84a2a4828210421082a98095426595649854815490545062605240515041) = box36647_6_gram282_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x84a2a4828210421082a98095426595649854815490545062605240515041 box36647_6_gram282_run0_eq (box36647_6_gram282_run8_eq)

def box36647_6_gram282 : Tree 11 := .close 15 0x84a2a4828210421082a98095426595649854815490545062605240515041
private theorem box36647_6_gram282_checked : box36647_6_gram282.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram281_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram282_run (by decide +kernel)

private def box36647_6_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram281_right.bind (run row36647Orientation.signs 8 0x40a8809540959085a0655084985490548054a0839562a462a0526052504290514051a321321085a942963176a17521656194956492649254915471547462504242515041))).map Grid.toRows)
private def box36647_6_gram283_run0 : Option (Grid 11) := box36647_6_gram283_run0Rows.map Grid.ofRows
private theorem box36647_6_gram283_run0_eq : (box36647_6_gram281_right.bind (run row36647Orientation.signs 8 0x40a8809540959085a0655084985490548054a0839562a462a0526052504290514051a321321085a942963176a17521656194956492649254915471547462504242515041)) = box36647_6_gram283_run0 := by decide +kernel

private def box36647_6_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram283_run0.bind (run row36647Orientation.signs 8 0x40a8809540959085a0655084985490548054a0839562a462a0526052504290514051a321321085a942963176a175216561949564))).map Grid.toRows)
private def box36647_6_gram283_run8 : Option (Grid 11) := box36647_6_gram283_run8Rows.map Grid.ofRows
private theorem box36647_6_gram283_run8_eq : (box36647_6_gram283_run0.bind (run row36647Orientation.signs 8 0x40a8809540959085a0655084985490548054a0839562a462a0526052504290514051a321321085a942963176a175216561949564)) = box36647_6_gram283_run8 := by decide +kernel

private def box36647_6_gram283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram283_run8.bind (run row36647Orientation.signs 8 0x40a8809540959085a0655084985490548054a0839562a462a0526052504290514051a321))).map Grid.toRows)
private def box36647_6_gram283_run16 : Option (Grid 11) := box36647_6_gram283_run16Rows.map Grid.ofRows
private theorem box36647_6_gram283_run16_eq : (box36647_6_gram283_run8.bind (run row36647Orientation.signs 8 0x40a8809540959085a0655084985490548054a0839562a462a0526052504290514051a321)) = box36647_6_gram283_run16 := by decide +kernel

private def box36647_6_gram283_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram283_run16.bind (run row36647Orientation.signs 8 0x40a8809540959085a0655084985490548054a083))).map Grid.toRows)
private def box36647_6_gram283_run24 : Option (Grid 11) := box36647_6_gram283_run24Rows.map Grid.ofRows
private theorem box36647_6_gram283_run24_eq : (box36647_6_gram283_run16.bind (run row36647Orientation.signs 8 0x40a8809540959085a0655084985490548054a083)) = box36647_6_gram283_run24 := by decide +kernel

private def box36647_6_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram283_run24.bind (run row36647Orientation.signs 2 0x40a88095))).map Grid.toRows)
private def box36647_6_gram283_run32 : Option (Grid 11) := box36647_6_gram283_run32Rows.map Grid.ofRows
private theorem box36647_6_gram283_run32_eq : (box36647_6_gram283_run24.bind (run row36647Orientation.signs 2 0x40a88095)) = box36647_6_gram283_run32 := by decide +kernel

private theorem box36647_6_gram283_run : box36647_6_gram281_right.bind (run row36647Orientation.signs 34 0x40a8809540959085a0655084985490548054a0839562a462a0526052504290514051a321321085a942963176a17521656194956492649254915471547462504242515041) = box36647_6_gram283_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x40a8809540959085a0655084985490548054a0839562a462a0526052504290514051a321321085a942963176a17521656194956492649254915471547462504242515041 box36647_6_gram283_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x40a8809540959085a0655084985490548054a0839562a462a0526052504290514051a321321085a942963176a175216561949564 box36647_6_gram283_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x40a8809540959085a0655084985490548054a0839562a462a0526052504290514051a321 box36647_6_gram283_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x40a8809540959085a0655084985490548054a083 box36647_6_gram283_run24_eq (box36647_6_gram283_run32_eq))))

def box36647_6_gram283 : Tree 11 := .close 34 0x40a8809540959085a0655084985490548054a0839562a462a0526052504290514051a321321085a942963176a17521656194956492649254915471547462504242515041
private theorem box36647_6_gram283_checked : box36647_6_gram283.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram281_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram283_run (by decide +kernel)

def box36647_6_gram281 : Tree 11 := .split 20 0x85a98095985463726152905185a985a676a521a586a4a964a75282a67495a765a465a26542659564 4 5 (6431044800242) box36647_6_gram282 box36647_6_gram283
private theorem box36647_6_gram281_checked : box36647_6_gram281.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram277_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram281_run box36647_6_gram281_left_eq box36647_6_gram281_right_eq box36647_6_gram282_checked box36647_6_gram283_checked

def box36647_6_gram277 : Tree 11 := .split 1 0x9864 5 6 (184507073086180) box36647_6_gram278 box36647_6_gram281
private theorem box36647_6_gram277_checked : box36647_6_gram277.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram269_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram277_run box36647_6_gram277_left_eq box36647_6_gram277_right_eq box36647_6_gram278_checked box36647_6_gram281_checked

def box36647_6_gram269 : Tree 11 := .split 2 0x42a6a465 4 6 (-159067640473905) box36647_6_gram270 box36647_6_gram277
private theorem box36647_6_gram269_checked : box36647_6_gram269.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram257_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram269_run box36647_6_gram269_left_eq box36647_6_gram269_right_eq box36647_6_gram270_checked box36647_6_gram277_checked

def box36647_6_gram257 : Tree 11 := .split 5 0x90419154a45140515041 4 6 (-171787356780043) box36647_6_gram258 box36647_6_gram269
private theorem box36647_6_gram257_checked : box36647_6_gram257.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram256_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram257_run box36647_6_gram257_left_eq box36647_6_gram257_right_eq box36647_6_gram258_checked box36647_6_gram269_checked

private def box36647_6_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram256_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_6_gram284_run0 : Option (Grid 11) := box36647_6_gram284_run0Rows.map Grid.ofRows
private theorem box36647_6_gram284_run0_eq : (box36647_6_gram256_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_6_gram284_run0 := by decide +kernel

private theorem box36647_6_gram284_run : box36647_6_gram256_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_6_gram284_run0 :=
  box36647_6_gram284_run0_eq

private def box36647_6_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram284_run0 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram284_left : Option (Grid 11) := box36647_6_gram284_leftRows.map Grid.ofRows
private theorem box36647_6_gram284_left_eq : splitChild? row36647Orientation.signs box36647_6_gram284_run0 0 0 4 6 (-171787356780043) false = box36647_6_gram284_left := by decide +kernel

private def box36647_6_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram284_run0 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram284_right : Option (Grid 11) := box36647_6_gram284_rightRows.map Grid.ofRows
private theorem box36647_6_gram284_right_eq : splitChild? row36647Orientation.signs box36647_6_gram284_run0 0 0 4 6 (-171787356780043) true = box36647_6_gram284_right := by decide +kernel

private def box36647_6_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram284_left.bind (run row36647Orientation.signs 8 0x429692544296925442969254429692544276a964429785a682a6a4967496746586949564))).map Grid.toRows)
private def box36647_6_gram285_run0 : Option (Grid 11) := box36647_6_gram285_run0Rows.map Grid.ofRows
private theorem box36647_6_gram285_run0_eq : (box36647_6_gram284_left.bind (run row36647Orientation.signs 8 0x429692544296925442969254429692544276a964429785a682a6a4967496746586949564)) = box36647_6_gram285_run0 := by decide +kernel

private def box36647_6_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram285_run0.bind (run row36647Orientation.signs 8 0x429692544296925442969254429692544276a964))).map Grid.toRows)
private def box36647_6_gram285_run8 : Option (Grid 11) := box36647_6_gram285_run8Rows.map Grid.ofRows
private theorem box36647_6_gram285_run8_eq : (box36647_6_gram285_run0.bind (run row36647Orientation.signs 8 0x429692544296925442969254429692544276a964)) = box36647_6_gram285_run8 := by decide +kernel

private def box36647_6_gram285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram285_run8.bind (run row36647Orientation.signs 2 0x42969254))).map Grid.toRows)
private def box36647_6_gram285_run16 : Option (Grid 11) := box36647_6_gram285_run16Rows.map Grid.ofRows
private theorem box36647_6_gram285_run16_eq : (box36647_6_gram285_run8.bind (run row36647Orientation.signs 2 0x42969254)) = box36647_6_gram285_run16 := by decide +kernel

private theorem box36647_6_gram285_run : box36647_6_gram284_left.bind (run row36647Orientation.signs 18 0x429692544296925442969254429692544276a964429785a682a6a4967496746586949564) = box36647_6_gram285_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x429692544296925442969254429692544276a964429785a682a6a4967496746586949564 box36647_6_gram285_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x429692544296925442969254429692544276a964 box36647_6_gram285_run8_eq (box36647_6_gram285_run16_eq))

private def box36647_6_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram285_run16 0 0 4 5 (31870477412518) false).map Grid.toRows)
private def box36647_6_gram285_left : Option (Grid 11) := box36647_6_gram285_leftRows.map Grid.ofRows
private theorem box36647_6_gram285_left_eq : splitChild? row36647Orientation.signs box36647_6_gram285_run16 0 0 4 5 (31870477412518) false = box36647_6_gram285_left := by decide +kernel

private def box36647_6_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram285_run16 0 0 4 5 (31870477412518) true).map Grid.toRows)
private def box36647_6_gram285_right : Option (Grid 11) := box36647_6_gram285_rightRows.map Grid.ofRows
private theorem box36647_6_gram285_right_eq : splitChild? row36647Orientation.signs box36647_6_gram285_run16 0 0 4 5 (31870477412518) true = box36647_6_gram285_right := by decide +kernel

private def box36647_6_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram285_left.bind (run row36647Orientation.signs 8 0x8154215485a921a942968195985491549562a96185a961949854925491549562a96185a9429661949854925491549562429692549562429692549562425142962194925491549562a96142514296619421949254915495624251429621949254915495624251429621949254915495624296925442969564925442514051))).map Grid.toRows)
private def box36647_6_gram286_run0 : Option (Grid 11) := box36647_6_gram286_run0Rows.map Grid.ofRows
private theorem box36647_6_gram286_run0_eq : (box36647_6_gram285_left.bind (run row36647Orientation.signs 8 0x8154215485a921a942968195985491549562a96185a961949854925491549562a96185a9429661949854925491549562429692549562429692549562425142962194925491549562a96142514296619421949254915495624251429621949254915495624251429621949254915495624296925442969564925442514051)) = box36647_6_gram286_run0 := by decide +kernel

private def box36647_6_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram286_run0.bind (run row36647Orientation.signs 8 0x8154215485a921a942968195985491549562a96185a961949854925491549562a96185a9429661949854925491549562429692549562429692549562425142962194925491549562a961425142966194219492549154956242514296219492549154956242514296219492549154))).map Grid.toRows)
private def box36647_6_gram286_run8 : Option (Grid 11) := box36647_6_gram286_run8Rows.map Grid.ofRows
private theorem box36647_6_gram286_run8_eq : (box36647_6_gram286_run0.bind (run row36647Orientation.signs 8 0x8154215485a921a942968195985491549562a96185a961949854925491549562a96185a9429661949854925491549562429692549562429692549562425142962194925491549562a961425142966194219492549154956242514296219492549154956242514296219492549154)) = box36647_6_gram286_run8 := by decide +kernel

private def box36647_6_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram286_run8.bind (run row36647Orientation.signs 8 0x8154215485a921a942968195985491549562a96185a961949854925491549562a96185a9429661949854925491549562429692549562429692549562425142962194925491549562a9614251429661942194925491549562425142962194))).map Grid.toRows)
private def box36647_6_gram286_run16 : Option (Grid 11) := box36647_6_gram286_run16Rows.map Grid.ofRows
private theorem box36647_6_gram286_run16_eq : (box36647_6_gram286_run8.bind (run row36647Orientation.signs 8 0x8154215485a921a942968195985491549562a96185a961949854925491549562a96185a9429661949854925491549562429692549562429692549562425142962194925491549562a9614251429661942194925491549562425142962194)) = box36647_6_gram286_run16 := by decide +kernel

private def box36647_6_gram286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram286_run16.bind (run row36647Orientation.signs 8 0x8154215485a921a942968195985491549562a96185a961949854925491549562a96185a9429661949854925491549562429692549562429692549562425142962194925491549562a96142514296))).map Grid.toRows)
private def box36647_6_gram286_run24 : Option (Grid 11) := box36647_6_gram286_run24Rows.map Grid.ofRows
private theorem box36647_6_gram286_run24_eq : (box36647_6_gram286_run16.bind (run row36647Orientation.signs 8 0x8154215485a921a942968195985491549562a96185a961949854925491549562a96185a9429661949854925491549562429692549562429692549562425142962194925491549562a96142514296)) = box36647_6_gram286_run24 := by decide +kernel

private def box36647_6_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram286_run24.bind (run row36647Orientation.signs 8 0x8154215485a921a942968195985491549562a96185a961949854925491549562a96185a94296619498549254915495624296925495624296925495624251))).map Grid.toRows)
private def box36647_6_gram286_run32 : Option (Grid 11) := box36647_6_gram286_run32Rows.map Grid.ofRows
private theorem box36647_6_gram286_run32_eq : (box36647_6_gram286_run24.bind (run row36647Orientation.signs 8 0x8154215485a921a942968195985491549562a96185a961949854925491549562a96185a94296619498549254915495624296925495624296925495624251)) = box36647_6_gram286_run32 := by decide +kernel

private def box36647_6_gram286_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram286_run32.bind (run row36647Orientation.signs 8 0x8154215485a921a942968195985491549562a96185a961949854925491549562a96185a942966194985492549154))).map Grid.toRows)
private def box36647_6_gram286_run40 : Option (Grid 11) := box36647_6_gram286_run40Rows.map Grid.ofRows
private theorem box36647_6_gram286_run40_eq : (box36647_6_gram286_run32.bind (run row36647Orientation.signs 8 0x8154215485a921a942968195985491549562a96185a961949854925491549562a96185a942966194985492549154)) = box36647_6_gram286_run40 := by decide +kernel

private def box36647_6_gram286_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram286_run40.bind (run row36647Orientation.signs 8 0x8154215485a921a942968195985491549562a96185a96194985492549154))).map Grid.toRows)
private def box36647_6_gram286_run48 : Option (Grid 11) := box36647_6_gram286_run48Rows.map Grid.ofRows
private theorem box36647_6_gram286_run48_eq : (box36647_6_gram286_run40.bind (run row36647Orientation.signs 8 0x8154215485a921a942968195985491549562a96185a96194985492549154)) = box36647_6_gram286_run48 := by decide +kernel

private def box36647_6_gram286_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram286_run48.bind (run row36647Orientation.signs 7 0x8154215485a921a9429681959854))).map Grid.toRows)
private def box36647_6_gram286_run56 : Option (Grid 11) := box36647_6_gram286_run56Rows.map Grid.ofRows
private theorem box36647_6_gram286_run56_eq : (box36647_6_gram286_run48.bind (run row36647Orientation.signs 7 0x8154215485a921a9429681959854)) = box36647_6_gram286_run56 := by decide +kernel

private theorem box36647_6_gram286_run : box36647_6_gram285_left.bind (run row36647Orientation.signs 63 0x8154215485a921a942968195985491549562a96185a961949854925491549562a96185a9429661949854925491549562429692549562429692549562425142962194925491549562a96142514296619421949254915495624251429621949254915495624251429621949254915495624296925442969564925442514051) = box36647_6_gram286_run56 :=
  run_from_eq row36647Orientation.signs 8 55 0x8154215485a921a942968195985491549562a96185a961949854925491549562a96185a9429661949854925491549562429692549562429692549562425142962194925491549562a96142514296619421949254915495624251429621949254915495624251429621949254915495624296925442969564925442514051 box36647_6_gram286_run0_eq (run_from_eq row36647Orientation.signs 8 47 0x8154215485a921a942968195985491549562a96185a961949854925491549562a96185a9429661949854925491549562429692549562429692549562425142962194925491549562a961425142966194219492549154956242514296219492549154956242514296219492549154 box36647_6_gram286_run8_eq (run_from_eq row36647Orientation.signs 8 39 0x8154215485a921a942968195985491549562a96185a961949854925491549562a96185a9429661949854925491549562429692549562429692549562425142962194925491549562a9614251429661942194925491549562425142962194 box36647_6_gram286_run16_eq (run_from_eq row36647Orientation.signs 8 31 0x8154215485a921a942968195985491549562a96185a961949854925491549562a96185a9429661949854925491549562429692549562429692549562425142962194925491549562a96142514296 box36647_6_gram286_run24_eq (run_from_eq row36647Orientation.signs 8 23 0x8154215485a921a942968195985491549562a96185a961949854925491549562a96185a94296619498549254915495624296925495624296925495624251 box36647_6_gram286_run32_eq (run_from_eq row36647Orientation.signs 8 15 0x8154215485a921a942968195985491549562a96185a961949854925491549562a96185a942966194985492549154 box36647_6_gram286_run40_eq (run_from_eq row36647Orientation.signs 8 7 0x8154215485a921a942968195985491549562a96185a96194985492549154 box36647_6_gram286_run48_eq (box36647_6_gram286_run56_eq)))))))

private def box36647_6_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram286_run56 0 0 5 6 (184507073086180) false).map Grid.toRows)
private def box36647_6_gram286_left : Option (Grid 11) := box36647_6_gram286_leftRows.map Grid.ofRows
private theorem box36647_6_gram286_left_eq : splitChild? row36647Orientation.signs box36647_6_gram286_run56 0 0 5 6 (184507073086180) false = box36647_6_gram286_left := by decide +kernel

private def box36647_6_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram286_run56 0 0 5 6 (184507073086180) true).map Grid.toRows)
private def box36647_6_gram286_right : Option (Grid 11) := box36647_6_gram286_rightRows.map Grid.ofRows
private theorem box36647_6_gram286_right_eq : splitChild? row36647Orientation.signs box36647_6_gram286_run56 0 0 5 6 (184507073086180) true = box36647_6_gram286_right := by decide +kernel

private def box36647_6_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram286_left.bind (run row36647Orientation.signs 8 0x408280524052504240818120821082a9a265508480544081405180415021))).map Grid.toRows)
private def box36647_6_gram287_run0 : Option (Grid 11) := box36647_6_gram287_run0Rows.map Grid.ofRows
private theorem box36647_6_gram287_run0_eq : (box36647_6_gram286_left.bind (run row36647Orientation.signs 8 0x408280524052504240818120821082a9a265508480544081405180415021)) = box36647_6_gram287_run0 := by decide +kernel

private def box36647_6_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram287_run0.bind (run row36647Orientation.signs 7 0x4082805240525042408181208210))).map Grid.toRows)
private def box36647_6_gram287_run8 : Option (Grid 11) := box36647_6_gram287_run8Rows.map Grid.ofRows
private theorem box36647_6_gram287_run8_eq : (box36647_6_gram287_run0.bind (run row36647Orientation.signs 7 0x4082805240525042408181208210)) = box36647_6_gram287_run8 := by decide +kernel

private theorem box36647_6_gram287_run : box36647_6_gram286_left.bind (run row36647Orientation.signs 15 0x408280524052504240818120821082a9a265508480544081405180415021) = box36647_6_gram287_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x408280524052504240818120821082a9a265508480544081405180415021 box36647_6_gram287_run0_eq (box36647_6_gram287_run8_eq)

def box36647_6_gram287 : Tree 11 := .close 15 0x408280524052504240818120821082a9a265508480544081405180415021
private theorem box36647_6_gram287_checked : box36647_6_gram287.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram286_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram287_run (by decide +kernel)

private def box36647_6_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram286_right.bind (run row36647Orientation.signs 8 0x504240818120821082a94296a265508498549254805495624081a961405180415021))).map Grid.toRows)
private def box36647_6_gram288_run0 : Option (Grid 11) := box36647_6_gram288_run0Rows.map Grid.ofRows
private theorem box36647_6_gram288_run0_eq : (box36647_6_gram286_right.bind (run row36647Orientation.signs 8 0x504240818120821082a94296a265508498549254805495624081a961405180415021)) = box36647_6_gram288_run0 := by decide +kernel

private def box36647_6_gram288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram288_run0.bind (run row36647Orientation.signs 8 0x504240818120821082a94296a26550849854))).map Grid.toRows)
private def box36647_6_gram288_run8 : Option (Grid 11) := box36647_6_gram288_run8Rows.map Grid.ofRows
private theorem box36647_6_gram288_run8_eq : (box36647_6_gram288_run0.bind (run row36647Orientation.signs 8 0x504240818120821082a94296a26550849854)) = box36647_6_gram288_run8 := by decide +kernel

private def box36647_6_gram288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram288_run8.bind (run row36647Orientation.signs 1 0x5042))).map Grid.toRows)
private def box36647_6_gram288_run16 : Option (Grid 11) := box36647_6_gram288_run16Rows.map Grid.ofRows
private theorem box36647_6_gram288_run16_eq : (box36647_6_gram288_run8.bind (run row36647Orientation.signs 1 0x5042)) = box36647_6_gram288_run16 := by decide +kernel

private theorem box36647_6_gram288_run : box36647_6_gram286_right.bind (run row36647Orientation.signs 17 0x504240818120821082a94296a265508498549254805495624081a961405180415021) = box36647_6_gram288_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x504240818120821082a94296a265508498549254805495624081a961405180415021 box36647_6_gram288_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x504240818120821082a94296a26550849854 box36647_6_gram288_run8_eq (box36647_6_gram288_run16_eq))

def box36647_6_gram288 : Tree 11 := .close 17 0x504240818120821082a94296a265508498549254805495624081a961405180415021
private theorem box36647_6_gram288_checked : box36647_6_gram288.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram286_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram288_run (by decide +kernel)

def box36647_6_gram286 : Tree 11 := .split 63 0x8154215485a921a942968195985491549562a96185a961949854925491549562a96185a9429661949854925491549562429692549562429692549562425142962194925491549562a96142514296619421949254915495624251429621949254915495624251429621949254915495624296925442969564925442514051 5 6 (184507073086180) box36647_6_gram287 box36647_6_gram288
private theorem box36647_6_gram286_checked : box36647_6_gram286.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram285_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram286_run box36647_6_gram286_left_eq box36647_6_gram286_right_eq box36647_6_gram287_checked box36647_6_gram288_checked

private def box36647_6_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram285_right.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a02181a94296a2656594985492549154215443729562a062a4529542a961425185a642962196619492549154615442967465a265659495648654925442514051))).map Grid.toRows)
private def box36647_6_gram289_run0 : Option (Grid 11) := box36647_6_gram289_run0Rows.map Grid.ofRows
private theorem box36647_6_gram289_run0_eq : (box36647_6_gram285_right.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a02181a94296a2656594985492549154215443729562a062a4529542a961425185a642962196619492549154615442967465a265659495648654925442514051)) = box36647_6_gram289_run0 := by decide +kernel

private def box36647_6_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram289_run0.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a02181a94296a2656594985492549154215443729562a062a4529542a961425185a64296219661949254915461544296))).map Grid.toRows)
private def box36647_6_gram289_run8 : Option (Grid 11) := box36647_6_gram289_run8Rows.map Grid.ofRows
private theorem box36647_6_gram289_run8_eq : (box36647_6_gram289_run0.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a02181a94296a2656594985492549154215443729562a062a4529542a961425185a64296219661949254915461544296)) = box36647_6_gram289_run8 := by decide +kernel

private def box36647_6_gram289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram289_run8.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a02181a94296a2656594985492549154215443729562a062a4529542a9614251))).map Grid.toRows)
private def box36647_6_gram289_run16 : Option (Grid 11) := box36647_6_gram289_run16Rows.map Grid.ofRows
private theorem box36647_6_gram289_run16_eq : (box36647_6_gram289_run8.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a02181a94296a2656594985492549154215443729562a062a4529542a9614251)) = box36647_6_gram289_run16 := by decide +kernel

private def box36647_6_gram289_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram289_run16.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a02181a94296a2656594985492549154))).map Grid.toRows)
private def box36647_6_gram289_run24 : Option (Grid 11) := box36647_6_gram289_run24Rows.map Grid.ofRows
private theorem box36647_6_gram289_run24_eq : (box36647_6_gram289_run16.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a02181a94296a2656594985492549154)) = box36647_6_gram289_run24 := by decide +kernel

private def box36647_6_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram289_run24.bind (run row36647Orientation.signs 7 0x21a0a120a2102154a083a3428041))).map Grid.toRows)
private def box36647_6_gram289_run32 : Option (Grid 11) := box36647_6_gram289_run32Rows.map Grid.ofRows
private theorem box36647_6_gram289_run32_eq : (box36647_6_gram289_run24.bind (run row36647Orientation.signs 7 0x21a0a120a2102154a083a3428041)) = box36647_6_gram289_run32 := by decide +kernel

private theorem box36647_6_gram289_run : box36647_6_gram285_right.bind (run row36647Orientation.signs 39 0x21a0a120a2102154a083a3428041a02181a94296a2656594985492549154215443729562a062a4529542a961425185a642962196619492549154615442967465a265659495648654925442514051) = box36647_6_gram289_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x21a0a120a2102154a083a3428041a02181a94296a2656594985492549154215443729562a062a4529542a961425185a642962196619492549154615442967465a265659495648654925442514051 box36647_6_gram289_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x21a0a120a2102154a083a3428041a02181a94296a2656594985492549154215443729562a062a4529542a961425185a64296219661949254915461544296 box36647_6_gram289_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x21a0a120a2102154a083a3428041a02181a94296a2656594985492549154215443729562a062a4529542a9614251 box36647_6_gram289_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x21a0a120a2102154a083a3428041a02181a94296a2656594985492549154 box36647_6_gram289_run24_eq (box36647_6_gram289_run32_eq))))

def box36647_6_gram289 : Tree 11 := .close 39 0x21a0a120a2102154a083a3428041a02181a94296a2656594985492549154215443729562a062a4529542a961425185a642962196619492549154615442967465a265659495648654925442514051
private theorem box36647_6_gram289_checked : box36647_6_gram289.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram285_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram289_run (by decide +kernel)

def box36647_6_gram285 : Tree 11 := .split 18 0x429692544296925442969254429692544276a964429785a682a6a4967496746586949564 4 5 (31870477412518) box36647_6_gram286 box36647_6_gram289
private theorem box36647_6_gram285_checked : box36647_6_gram285.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram284_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram285_run box36647_6_gram285_left_eq box36647_6_gram285_right_eq box36647_6_gram286_checked box36647_6_gram289_checked

private def box36647_6_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram284_right.bind (run row36647Orientation.signs 1 0x9564))).map Grid.toRows)
private def box36647_6_gram290_run0 : Option (Grid 11) := box36647_6_gram290_run0Rows.map Grid.ofRows
private theorem box36647_6_gram290_run0_eq : (box36647_6_gram284_right.bind (run row36647Orientation.signs 1 0x9564)) = box36647_6_gram290_run0 := by decide +kernel

private theorem box36647_6_gram290_run : box36647_6_gram284_right.bind (run row36647Orientation.signs 1 0x9564) = box36647_6_gram290_run0 :=
  box36647_6_gram290_run0_eq

private def box36647_6_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram290_run0 0 0 4 5 (31870477412518) false).map Grid.toRows)
private def box36647_6_gram290_left : Option (Grid 11) := box36647_6_gram290_leftRows.map Grid.ofRows
private theorem box36647_6_gram290_left_eq : splitChild? row36647Orientation.signs box36647_6_gram290_run0 0 0 4 5 (31870477412518) false = box36647_6_gram290_left := by decide +kernel

private def box36647_6_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram290_run0 0 0 4 5 (31870477412518) true).map Grid.toRows)
private def box36647_6_gram290_right : Option (Grid 11) := box36647_6_gram290_rightRows.map Grid.ofRows
private theorem box36647_6_gram290_right_eq : splitChild? row36647Orientation.signs box36647_6_gram290_run0 0 0 4 5 (31870477412518) true = box36647_6_gram290_right := by decide +kernel

private def box36647_6_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram290_left.bind (run row36647Orientation.signs 8 0x5084805440518041402185a981a985a642968694986495624052a96150219264915421549562645261524251429621949264925491549562425142962176925442969254615242514296217661949154615292a1a96495649154a451))).map Grid.toRows)
private def box36647_6_gram291_run0 : Option (Grid 11) := box36647_6_gram291_run0Rows.map Grid.ofRows
private theorem box36647_6_gram291_run0_eq : (box36647_6_gram290_left.bind (run row36647Orientation.signs 8 0x5084805440518041402185a981a985a642968694986495624052a96150219264915421549562645261524251429621949264925491549562425142962176925442969254615242514296217661949154615292a1a96495649154a451)) = box36647_6_gram291_run0 := by decide +kernel

private def box36647_6_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram291_run0.bind (run row36647Orientation.signs 8 0x5084805440518041402185a981a985a642968694986495624052a961502192649154215495626452615242514296219492649254915495624251429621769254429692546152425142962176))).map Grid.toRows)
private def box36647_6_gram291_run8 : Option (Grid 11) := box36647_6_gram291_run8Rows.map Grid.ofRows
private theorem box36647_6_gram291_run8_eq : (box36647_6_gram291_run0.bind (run row36647Orientation.signs 8 0x5084805440518041402185a981a985a642968694986495624052a961502192649154215495626452615242514296219492649254915495624251429621769254429692546152425142962176)) = box36647_6_gram291_run8 := by decide +kernel

private def box36647_6_gram291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram291_run8.bind (run row36647Orientation.signs 8 0x5084805440518041402185a981a985a642968694986495624052a9615021926491542154956264526152425142962194926492549154956242514296))).map Grid.toRows)
private def box36647_6_gram291_run16 : Option (Grid 11) := box36647_6_gram291_run16Rows.map Grid.ofRows
private theorem box36647_6_gram291_run16_eq : (box36647_6_gram291_run8.bind (run row36647Orientation.signs 8 0x5084805440518041402185a981a985a642968694986495624052a9615021926491542154956264526152425142962194926492549154956242514296)) = box36647_6_gram291_run16 := by decide +kernel

private def box36647_6_gram291_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram291_run16.bind (run row36647Orientation.signs 8 0x5084805440518041402185a981a985a642968694986495624052a96150219264915421549562645261524251))).map Grid.toRows)
private def box36647_6_gram291_run24 : Option (Grid 11) := box36647_6_gram291_run24Rows.map Grid.ofRows
private theorem box36647_6_gram291_run24_eq : (box36647_6_gram291_run16.bind (run row36647Orientation.signs 8 0x5084805440518041402185a981a985a642968694986495624052a96150219264915421549562645261524251)) = box36647_6_gram291_run24 := by decide +kernel

private def box36647_6_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram291_run24.bind (run row36647Orientation.signs 8 0x5084805440518041402185a981a985a642968694986495624052a961))).map Grid.toRows)
private def box36647_6_gram291_run32 : Option (Grid 11) := box36647_6_gram291_run32Rows.map Grid.ofRows
private theorem box36647_6_gram291_run32_eq : (box36647_6_gram291_run24.bind (run row36647Orientation.signs 8 0x5084805440518041402185a981a985a642968694986495624052a961)) = box36647_6_gram291_run32 := by decide +kernel

private def box36647_6_gram291_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram291_run32.bind (run row36647Orientation.signs 6 0x5084805440518041402185a9))).map Grid.toRows)
private def box36647_6_gram291_run40 : Option (Grid 11) := box36647_6_gram291_run40Rows.map Grid.ofRows
private theorem box36647_6_gram291_run40_eq : (box36647_6_gram291_run32.bind (run row36647Orientation.signs 6 0x5084805440518041402185a9)) = box36647_6_gram291_run40 := by decide +kernel

private theorem box36647_6_gram291_run : box36647_6_gram290_left.bind (run row36647Orientation.signs 46 0x5084805440518041402185a981a985a642968694986495624052a96150219264915421549562645261524251429621949264925491549562425142962176925442969254615242514296217661949154615292a1a96495649154a451) = box36647_6_gram291_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x5084805440518041402185a981a985a642968694986495624052a96150219264915421549562645261524251429621949264925491549562425142962176925442969254615242514296217661949154615292a1a96495649154a451 box36647_6_gram291_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x5084805440518041402185a981a985a642968694986495624052a961502192649154215495626452615242514296219492649254915495624251429621769254429692546152425142962176 box36647_6_gram291_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x5084805440518041402185a981a985a642968694986495624052a9615021926491542154956264526152425142962194926492549154956242514296 box36647_6_gram291_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x5084805440518041402185a981a985a642968694986495624052a96150219264915421549562645261524251 box36647_6_gram291_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x5084805440518041402185a981a985a642968694986495624052a961 box36647_6_gram291_run32_eq (box36647_6_gram291_run40_eq)))))

def box36647_6_gram291 : Tree 11 := .close 46 0x5084805440518041402185a981a985a642968694986495624052a96150219264915421549562645261524251429621949264925491549562425142962176925442969254615242514296217661949154615292a1a96495649154a451
private theorem box36647_6_gram291_checked : box36647_6_gram291.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram290_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram291_run (by decide +kernel)

private def box36647_6_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram290_right.bind (run row36647Orientation.signs 8 0x964242512194926492544296925492a142514296a964925195649154))).map Grid.toRows)
private def box36647_6_gram292_run0 : Option (Grid 11) := box36647_6_gram292_run0Rows.map Grid.ofRows
private theorem box36647_6_gram292_run0_eq : (box36647_6_gram290_right.bind (run row36647Orientation.signs 8 0x964242512194926492544296925492a142514296a964925195649154)) = box36647_6_gram292_run0 := by decide +kernel

private def box36647_6_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram292_run0.bind (run row36647Orientation.signs 6 0x964242512194926492544296))).map Grid.toRows)
private def box36647_6_gram292_run8 : Option (Grid 11) := box36647_6_gram292_run8Rows.map Grid.ofRows
private theorem box36647_6_gram292_run8_eq : (box36647_6_gram292_run0.bind (run row36647Orientation.signs 6 0x964242512194926492544296)) = box36647_6_gram292_run8 := by decide +kernel

private theorem box36647_6_gram292_run : box36647_6_gram290_right.bind (run row36647Orientation.signs 14 0x964242512194926492544296925492a142514296a964925195649154) = box36647_6_gram292_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x964242512194926492544296925492a142514296a964925195649154 box36647_6_gram292_run0_eq (box36647_6_gram292_run8_eq)

def box36647_6_gram292 : Tree 11 := .close 14 0x964242512194926492544296925492a142514296a964925195649154
private theorem box36647_6_gram292_checked : box36647_6_gram292.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram290_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram292_run (by decide +kernel)

def box36647_6_gram290 : Tree 11 := .split 1 0x9564 4 5 (31870477412518) box36647_6_gram291 box36647_6_gram292
private theorem box36647_6_gram290_checked : box36647_6_gram290.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram284_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram290_run box36647_6_gram290_left_eq box36647_6_gram290_right_eq box36647_6_gram291_checked box36647_6_gram292_checked

def box36647_6_gram284 : Tree 11 := .split 1 0x4251 4 6 (-171787356780043) box36647_6_gram285 box36647_6_gram290
private theorem box36647_6_gram284_checked : box36647_6_gram284.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram256_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram284_run box36647_6_gram284_left_eq box36647_6_gram284_right_eq box36647_6_gram285_checked box36647_6_gram290_checked

def box36647_6_gram256 : Tree 11 := .split 5 0x927676a5a75221a5a265 4 5 (19150761106380) box36647_6_gram257 box36647_6_gram284
theorem box36647_6_gram256_checked : box36647_6_gram256.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram216_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram256_run box36647_6_gram256_left_eq box36647_6_gram256_right_eq box36647_6_gram257_checked box36647_6_gram284_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
