module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

/-! # Gram checks for row 19941 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_19_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram45_right.bind (run row19941Orientation.signs 2 0x708387b3))).map Grid.toRows)
private def box19941_19_gram67_run0 : Option (Grid 12) := box19941_19_gram67_run0Rows.map Grid.ofRows
private theorem box19941_19_gram67_run0_eq : (box19941_19_gram45_right.bind (run row19941Orientation.signs 2 0x708387b3)) = box19941_19_gram67_run0 := by decide +kernel

private theorem box19941_19_gram67_run : box19941_19_gram45_right.bind (run row19941Orientation.signs 2 0x708387b3) = box19941_19_gram67_run0 :=
  box19941_19_gram67_run0_eq

private def box19941_19_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram67_run0 0 0 4 11 (46813935644152) false).map Grid.toRows)
private def box19941_19_gram67_left : Option (Grid 12) := box19941_19_gram67_leftRows.map Grid.ofRows
private theorem box19941_19_gram67_left_eq : splitChild? row19941Orientation.signs box19941_19_gram67_run0 0 0 4 11 (46813935644152) false = box19941_19_gram67_left := by decide +kernel

private def box19941_19_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram67_run0 0 0 4 11 (46813935644152) true).map Grid.toRows)
private def box19941_19_gram67_right : Option (Grid 12) := box19941_19_gram67_rightRows.map Grid.ofRows
private theorem box19941_19_gram67_right_eq : splitChild? row19941Orientation.signs box19941_19_gram67_run0 0 0 4 11 (46813935644152) true = box19941_19_gram67_right := by decide +kernel

private theorem box19941_19_gram68_run : box19941_19_gram67_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram67_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram67_left

private def box19941_19_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram67_left 0 0 1 11 (58290243255844) false).map Grid.toRows)
private def box19941_19_gram68_left : Option (Grid 12) := box19941_19_gram68_leftRows.map Grid.ofRows
private theorem box19941_19_gram68_left_eq : splitChild? row19941Orientation.signs box19941_19_gram67_left 0 0 1 11 (58290243255844) false = box19941_19_gram68_left := by decide +kernel

private def box19941_19_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram67_left 0 0 1 11 (58290243255844) true).map Grid.toRows)
private def box19941_19_gram68_right : Option (Grid 12) := box19941_19_gram68_rightRows.map Grid.ofRows
private theorem box19941_19_gram68_right_eq : splitChild? row19941Orientation.signs box19941_19_gram67_left 0 0 1 11 (58290243255844) true = box19941_19_gram68_right := by decide +kernel

private def box19941_19_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram68_left.bind (run row19941Orientation.signs 7 0x4351b65254b1b671b251b051b731))).map Grid.toRows)
private def box19941_19_gram69_run0 : Option (Grid 12) := box19941_19_gram69_run0Rows.map Grid.ofRows
private theorem box19941_19_gram69_run0_eq : (box19941_19_gram68_left.bind (run row19941Orientation.signs 7 0x4351b65254b1b671b251b051b731)) = box19941_19_gram69_run0 := by decide +kernel

private theorem box19941_19_gram69_run : box19941_19_gram68_left.bind (run row19941Orientation.signs 7 0x4351b65254b1b671b251b051b731) = box19941_19_gram69_run0 :=
  box19941_19_gram69_run0_eq

private def box19941_19_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram69_run0 0 0 3 11 (-127148088925997) false).map Grid.toRows)
private def box19941_19_gram69_left : Option (Grid 12) := box19941_19_gram69_leftRows.map Grid.ofRows
private theorem box19941_19_gram69_left_eq : splitChild? row19941Orientation.signs box19941_19_gram69_run0 0 0 3 11 (-127148088925997) false = box19941_19_gram69_left := by decide +kernel

private def box19941_19_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram69_run0 0 0 3 11 (-127148088925997) true).map Grid.toRows)
private def box19941_19_gram69_right : Option (Grid 12) := box19941_19_gram69_rightRows.map Grid.ofRows
private theorem box19941_19_gram69_right_eq : splitChild? row19941Orientation.signs box19941_19_gram69_run0 0 0 3 11 (-127148088925997) true = box19941_19_gram69_right := by decide +kernel

private def box19941_19_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram69_left.bind (run row19941Orientation.signs 32 0x653161b05360b6406540b63060b4b0545062b6526052653264b16351b25161b0b680213061b460b48694b652605265326351b25164b061b0b68086942153605265326351534164b061b06052653243b1b67184b061b063204310605250b140b1b031b073708187b381b3b671b731))).map Grid.toRows)
private def box19941_19_gram70_run0 : Option (Grid 12) := box19941_19_gram70_run0Rows.map Grid.ofRows
private theorem box19941_19_gram70_run0_eq : (box19941_19_gram69_left.bind (run row19941Orientation.signs 32 0x653161b05360b6406540b63060b4b0545062b6526052653264b16351b25161b0b680213061b460b48694b652605265326351b25164b061b0b68086942153605265326351534164b061b06052653243b1b67184b061b063204310605250b140b1b031b073708187b381b3b671b731)) = box19941_19_gram70_run0 := by decide +kernel

private def box19941_19_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram70_run0.bind (run row19941Orientation.signs 23 0x653161b05360b6406540b63060b4b0545062b6526052653264b16351b25161b0b680213061b460b48694b6526052))).map Grid.toRows)
private def box19941_19_gram70_run32 : Option (Grid 12) := box19941_19_gram70_run32Rows.map Grid.ofRows
private theorem box19941_19_gram70_run32_eq : (box19941_19_gram70_run0.bind (run row19941Orientation.signs 23 0x653161b05360b6406540b63060b4b0545062b6526052653264b16351b25161b0b680213061b460b48694b6526052)) = box19941_19_gram70_run32 := by decide +kernel

private theorem box19941_19_gram70_run : box19941_19_gram69_left.bind (run row19941Orientation.signs 55 0x653161b05360b6406540b63060b4b0545062b6526052653264b16351b25161b0b680213061b460b48694b652605265326351b25164b061b0b68086942153605265326351534164b061b06052653243b1b67184b061b063204310605250b140b1b031b073708187b381b3b671b731) = box19941_19_gram70_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x653161b05360b6406540b63060b4b0545062b6526052653264b16351b25161b0b680213061b460b48694b652605265326351b25164b061b0b68086942153605265326351534164b061b06052653243b1b67184b061b063204310605250b140b1b031b073708187b381b3b671b731 box19941_19_gram70_run0_eq (box19941_19_gram70_run32_eq)

def box19941_19_gram70 : Tree 12 := .close 55 0x653161b05360b6406540b63060b4b0545062b6526052653264b16351b25161b0b680213061b460b48694b652605265326351b25164b061b0b68086942153605265326351534164b061b06052653243b1b67184b061b063204310605250b140b1b031b073708187b381b3b671b731
private theorem box19941_19_gram70_checked : box19941_19_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram69_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram70_run (by decide +kernel)

private def box19941_19_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram69_right.bind (run row19941Orientation.signs 28 0x6350654063406520632060b450b4b05454b3b4536052653253b1b6716351543164b061b0b7305310605243b170b150b140b1b03143bab073))).map Grid.toRows)
private def box19941_19_gram71_run0 : Option (Grid 12) := box19941_19_gram71_run0Rows.map Grid.ofRows
private theorem box19941_19_gram71_run0_eq : (box19941_19_gram69_right.bind (run row19941Orientation.signs 28 0x6350654063406520632060b450b4b05454b3b4536052653253b1b6716351543164b061b0b7305310605243b170b150b140b1b03143bab073)) = box19941_19_gram71_run0 := by decide +kernel

private theorem box19941_19_gram71_run : box19941_19_gram69_right.bind (run row19941Orientation.signs 28 0x6350654063406520632060b450b4b05454b3b4536052653253b1b6716351543164b061b0b7305310605243b170b150b140b1b03143bab073) = box19941_19_gram71_run0 :=
  box19941_19_gram71_run0_eq

def box19941_19_gram71 : Tree 12 := .close 28 0x6350654063406520632060b450b4b05454b3b4536052653253b1b6716351543164b061b0b7305310605243b170b150b140b1b03143bab073
private theorem box19941_19_gram71_checked : box19941_19_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram69_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram71_run (by decide +kernel)

def box19941_19_gram69 : Tree 12 := .split 7 0x4351b65254b1b671b251b051b731 3 11 (-127148088925997) box19941_19_gram70 box19941_19_gram71
private theorem box19941_19_gram69_checked : box19941_19_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram68_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram69_run box19941_19_gram69_left_eq box19941_19_gram69_right_eq box19941_19_gram70_checked box19941_19_gram71_checked

private def box19941_19_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram68_right.bind (run row19941Orientation.signs 4 0xb652b251b051b731))).map Grid.toRows)
private def box19941_19_gram72_run0 : Option (Grid 12) := box19941_19_gram72_run0Rows.map Grid.ofRows
private theorem box19941_19_gram72_run0_eq : (box19941_19_gram68_right.bind (run row19941Orientation.signs 4 0xb652b251b051b731)) = box19941_19_gram72_run0 := by decide +kernel

private theorem box19941_19_gram72_run : box19941_19_gram68_right.bind (run row19941Orientation.signs 4 0xb652b251b051b731) = box19941_19_gram72_run0 :=
  box19941_19_gram72_run0_eq

private def box19941_19_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram72_run0 0 0 3 11 (-127148088925997) false).map Grid.toRows)
private def box19941_19_gram72_left : Option (Grid 12) := box19941_19_gram72_leftRows.map Grid.ofRows
private theorem box19941_19_gram72_left_eq : splitChild? row19941Orientation.signs box19941_19_gram72_run0 0 0 3 11 (-127148088925997) false = box19941_19_gram72_left := by decide +kernel

private def box19941_19_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram72_run0 0 0 3 11 (-127148088925997) true).map Grid.toRows)
private def box19941_19_gram72_right : Option (Grid 12) := box19941_19_gram72_rightRows.map Grid.ofRows
private theorem box19941_19_gram72_right_eq : splitChild? row19941Orientation.signs box19941_19_gram72_run0 0 0 3 11 (-127148088925997) true = box19941_19_gram72_right := by decide +kernel

private def box19941_19_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram72_left.bind (run row19941Orientation.signs 14 0x605265326320b073605250b1708171838173b073708187b381b3b731))).map Grid.toRows)
private def box19941_19_gram73_run0 : Option (Grid 12) := box19941_19_gram73_run0Rows.map Grid.ofRows
private theorem box19941_19_gram73_run0_eq : (box19941_19_gram72_left.bind (run row19941Orientation.signs 14 0x605265326320b073605250b1708171838173b073708187b381b3b731)) = box19941_19_gram73_run0 := by decide +kernel

private theorem box19941_19_gram73_run : box19941_19_gram72_left.bind (run row19941Orientation.signs 14 0x605265326320b073605250b1708171838173b073708187b381b3b731) = box19941_19_gram73_run0 :=
  box19941_19_gram73_run0_eq

private def box19941_19_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram73_run0 0 0 4 11 (35337628032460) false).map Grid.toRows)
private def box19941_19_gram73_left : Option (Grid 12) := box19941_19_gram73_leftRows.map Grid.ofRows
private theorem box19941_19_gram73_left_eq : splitChild? row19941Orientation.signs box19941_19_gram73_run0 0 0 4 11 (35337628032460) false = box19941_19_gram73_left := by decide +kernel

private def box19941_19_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram73_run0 0 0 4 11 (35337628032460) true).map Grid.toRows)
private def box19941_19_gram73_right : Option (Grid 12) := box19941_19_gram73_rightRows.map Grid.ofRows
private theorem box19941_19_gram73_right_eq : splitChild? row19941Orientation.signs box19941_19_gram73_run0 0 0 4 11 (35337628032460) true = box19941_19_gram73_right := by decide +kernel

private def box19941_19_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram73_left.bind (run row19941Orientation.signs 9 0x60b4b6714031612043baa2b5a5b4a1b443b1))).map Grid.toRows)
private def box19941_19_gram74_run0 : Option (Grid 12) := box19941_19_gram74_run0Rows.map Grid.ofRows
private theorem box19941_19_gram74_run0_eq : (box19941_19_gram73_left.bind (run row19941Orientation.signs 9 0x60b4b6714031612043baa2b5a5b4a1b443b1)) = box19941_19_gram74_run0 := by decide +kernel

private theorem box19941_19_gram74_run : box19941_19_gram73_left.bind (run row19941Orientation.signs 9 0x60b4b6714031612043baa2b5a5b4a1b443b1) = box19941_19_gram74_run0 :=
  box19941_19_gram74_run0_eq

private def box19941_19_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram74_run0 0 0 1 11 (64028397061690) false).map Grid.toRows)
private def box19941_19_gram74_left : Option (Grid 12) := box19941_19_gram74_leftRows.map Grid.ofRows
private theorem box19941_19_gram74_left_eq : splitChild? row19941Orientation.signs box19941_19_gram74_run0 0 0 1 11 (64028397061690) false = box19941_19_gram74_left := by decide +kernel

private def box19941_19_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram74_run0 0 0 1 11 (64028397061690) true).map Grid.toRows)
private def box19941_19_gram74_right : Option (Grid 12) := box19941_19_gram74_rightRows.map Grid.ofRows
private theorem box19941_19_gram74_right_eq : splitChild? row19941Orientation.signs box19941_19_gram74_run0 0 0 1 11 (64028397061690) true = box19941_19_gram74_right := by decide +kernel

private def box19941_19_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram74_left.bind (run row19941Orientation.signs 32 0x809480a3906240b19231a8b084b093b860b49184a0b380a3b051903184b0b680b940a0b380a390625062a0b1b051928660b48694918482a3a253506284b064b0b680321060b48694a8b32153b652b251b051a051a341534184b064b0b6802130321043ba869421535062605250b140b14351a341534184b064b0a5b4a1b460b4b073b652605264b154b150b140b1b671b251b051b7316120))).map Grid.toRows)
private def box19941_19_gram75_run0 : Option (Grid 12) := box19941_19_gram75_run0Rows.map Grid.ofRows
private theorem box19941_19_gram75_run0_eq : (box19941_19_gram74_left.bind (run row19941Orientation.signs 32 0x809480a3906240b19231a8b084b093b860b49184a0b380a3b051903184b0b680b940a0b380a390625062a0b1b051928660b48694918482a3a253506284b064b0b680321060b48694a8b32153b652b251b051a051a341534184b064b0b6802130321043ba869421535062605250b140b14351a341534184b064b0a5b4a1b460b4b073b652605264b154b150b140b1b671b251b051b7316120)) = box19941_19_gram75_run0 := by decide +kernel

private def box19941_19_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram75_run0.bind (run row19941Orientation.signs 32 0x809480a3906240b19231a8b084b093b860b49184a0b380a3b051903184b0b680b940a0b380a390625062a0b1b051928660b48694918482a3a253506284b064b0b680321060b48694a8b32153b652b251b051a051a3415341))).map Grid.toRows)
private def box19941_19_gram75_run32 : Option (Grid 12) := box19941_19_gram75_run32Rows.map Grid.ofRows
private theorem box19941_19_gram75_run32_eq : (box19941_19_gram75_run0.bind (run row19941Orientation.signs 32 0x809480a3906240b19231a8b084b093b860b49184a0b380a3b051903184b0b680b940a0b380a390625062a0b1b051928660b48694918482a3a253506284b064b0b680321060b48694a8b32153b652b251b051a051a3415341)) = box19941_19_gram75_run32 := by decide +kernel

private def box19941_19_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram75_run32.bind (run row19941Orientation.signs 12 0x809480a3906240b19231a8b084b093b860b49184a0b380a3))).map Grid.toRows)
private def box19941_19_gram75_run64 : Option (Grid 12) := box19941_19_gram75_run64Rows.map Grid.ofRows
private theorem box19941_19_gram75_run64_eq : (box19941_19_gram75_run32.bind (run row19941Orientation.signs 12 0x809480a3906240b19231a8b084b093b860b49184a0b380a3)) = box19941_19_gram75_run64 := by decide +kernel

private theorem box19941_19_gram75_run : box19941_19_gram74_left.bind (run row19941Orientation.signs 76 0x809480a3906240b19231a8b084b093b860b49184a0b380a3b051903184b0b680b940a0b380a390625062a0b1b051928660b48694918482a3a253506284b064b0b680321060b48694a8b32153b652b251b051a051a341534184b064b0b6802130321043ba869421535062605250b140b14351a341534184b064b0a5b4a1b460b4b073b652605264b154b150b140b1b671b251b051b7316120) = box19941_19_gram75_run64 :=
  run_from_eq row19941Orientation.signs 32 44 0x809480a3906240b19231a8b084b093b860b49184a0b380a3b051903184b0b680b940a0b380a390625062a0b1b051928660b48694918482a3a253506284b064b0b680321060b48694a8b32153b652b251b051a051a341534184b064b0b6802130321043ba869421535062605250b140b14351a341534184b064b0a5b4a1b460b4b073b652605264b154b150b140b1b671b251b051b7316120 box19941_19_gram75_run0_eq (run_from_eq row19941Orientation.signs 32 12 0x809480a3906240b19231a8b084b093b860b49184a0b380a3b051903184b0b680b940a0b380a390625062a0b1b051928660b48694918482a3a253506284b064b0b680321060b48694a8b32153b652b251b051a051a3415341 box19941_19_gram75_run32_eq (box19941_19_gram75_run64_eq))

def box19941_19_gram75 : Tree 12 := .close 76 0x809480a3906240b19231a8b084b093b860b49184a0b380a3b051903184b0b680b940a0b380a390625062a0b1b051928660b48694918482a3a253506284b064b0b680321060b48694a8b32153b652b251b051a051a341534184b064b0b6802130321043ba869421535062605250b140b14351a341534184b064b0a5b4a1b460b4b073b652605264b154b150b140b1b671b251b051b7316120
private theorem box19941_19_gram75_checked : box19941_19_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram74_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram75_run (by decide +kernel)

private def box19941_19_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram74_right.bind (run row19941Orientation.signs 32 0x4098809480a390626052a05184b06520928660b4869482a380a3b073a2539031403184b064b0b680321043bab6a786949184a8b3a0b3b7a380a321536052a0b150b1a671a051a3415341403184b064b0612043bab6a7a5b4a1b4a8b3b073605254b1a3b143b150b140b1b671a671b731b0316120))).map Grid.toRows)
private def box19941_19_gram76_run0 : Option (Grid 12) := box19941_19_gram76_run0Rows.map Grid.ofRows
private theorem box19941_19_gram76_run0_eq : (box19941_19_gram74_right.bind (run row19941Orientation.signs 32 0x4098809480a390626052a05184b06520928660b4869482a380a3b073a2539031403184b064b0b680321043bab6a786949184a8b3a0b3b7a380a321536052a0b150b1a671a051a3415341403184b064b0612043bab6a7a5b4a1b4a8b3b073605254b1a3b143b150b140b1b671a671b731b0316120)) = box19941_19_gram76_run0 := by decide +kernel

private def box19941_19_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram76_run0.bind (run row19941Orientation.signs 26 0x4098809480a390626052a05184b06520928660b4869482a380a3b073a2539031403184b064b0b680321043bab6a786949184a8b3))).map Grid.toRows)
private def box19941_19_gram76_run32 : Option (Grid 12) := box19941_19_gram76_run32Rows.map Grid.ofRows
private theorem box19941_19_gram76_run32_eq : (box19941_19_gram76_run0.bind (run row19941Orientation.signs 26 0x4098809480a390626052a05184b06520928660b4869482a380a3b073a2539031403184b064b0b680321043bab6a786949184a8b3)) = box19941_19_gram76_run32 := by decide +kernel

private theorem box19941_19_gram76_run : box19941_19_gram74_right.bind (run row19941Orientation.signs 58 0x4098809480a390626052a05184b06520928660b4869482a380a3b073a2539031403184b064b0b680321043bab6a786949184a8b3a0b3b7a380a321536052a0b150b1a671a051a3415341403184b064b0612043bab6a7a5b4a1b4a8b3b073605254b1a3b143b150b140b1b671a671b731b0316120) = box19941_19_gram76_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0x4098809480a390626052a05184b06520928660b4869482a380a3b073a2539031403184b064b0b680321043bab6a786949184a8b3a0b3b7a380a321536052a0b150b1a671a051a3415341403184b064b0612043bab6a7a5b4a1b4a8b3b073605254b1a3b143b150b140b1b671a671b731b0316120 box19941_19_gram76_run0_eq (box19941_19_gram76_run32_eq)

def box19941_19_gram76 : Tree 12 := .close 58 0x4098809480a390626052a05184b06520928660b4869482a380a3b073a2539031403184b064b0b680321043bab6a786949184a8b3a0b3b7a380a321536052a0b150b1a671a051a3415341403184b064b0612043bab6a7a5b4a1b4a8b3b073605254b1a3b143b150b140b1b671a671b731b0316120
private theorem box19941_19_gram76_checked : box19941_19_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram74_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram76_run (by decide +kernel)

def box19941_19_gram74 : Tree 12 := .split 9 0x60b4b6714031612043baa2b5a5b4a1b443b1 1 11 (64028397061690) box19941_19_gram75 box19941_19_gram76
private theorem box19941_19_gram74_checked : box19941_19_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram73_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram74_run box19941_19_gram74_left_eq box19941_19_gram74_right_eq box19941_19_gram75_checked box19941_19_gram76_checked

private def box19941_19_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram73_right.bind (run row19941Orientation.signs 11 0x612061b460b464b1b671612060b4b671a051a1b440b1))).map Grid.toRows)
private def box19941_19_gram77_run0 : Option (Grid 12) := box19941_19_gram77_run0Rows.map Grid.ofRows
private theorem box19941_19_gram77_run0_eq : (box19941_19_gram73_right.bind (run row19941Orientation.signs 11 0x612061b460b464b1b671612060b4b671a051a1b440b1)) = box19941_19_gram77_run0 := by decide +kernel

private theorem box19941_19_gram77_run : box19941_19_gram73_right.bind (run row19941Orientation.signs 11 0x612061b460b464b1b671612060b4b671a051a1b440b1) = box19941_19_gram77_run0 :=
  box19941_19_gram77_run0_eq

private def box19941_19_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram77_run0 0 0 1 11 (64028397061690) false).map Grid.toRows)
private def box19941_19_gram77_left : Option (Grid 12) := box19941_19_gram77_leftRows.map Grid.ofRows
private theorem box19941_19_gram77_left_eq : splitChild? row19941Orientation.signs box19941_19_gram77_run0 0 0 1 11 (64028397061690) false = box19941_19_gram77_left := by decide +kernel

private def box19941_19_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram77_run0 0 0 1 11 (64028397061690) true).map Grid.toRows)
private def box19941_19_gram77_right : Option (Grid 12) := box19941_19_gram77_rightRows.map Grid.ofRows
private theorem box19941_19_gram77_right_eq : splitChild? row19941Orientation.signs box19941_19_gram77_run0 0 0 1 11 (64028397061690) true = box19941_19_gram77_right := by decide +kernel

private def box19941_19_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram77_left.bind (run row19941Orientation.signs 32 0x8094906292719761613061b460b49184976484b064b063b0b680b6a7637560b48694b05184b064b0b680a6306520a0b460b48694b054506264b0b68060b4869464b0b68075bab6a786946052a5b164b150b140b1a05184b0a6306320612074baa5b4a1b461b4a0b460b4b073b652605274b164b154b1a3b1a0b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_19_gram78_run0 : Option (Grid 12) := box19941_19_gram78_run0Rows.map Grid.ofRows
private theorem box19941_19_gram78_run0_eq : (box19941_19_gram77_left.bind (run row19941Orientation.signs 32 0x8094906292719761613061b460b49184976484b064b063b0b680b6a7637560b48694b05184b064b0b680a6306520a0b460b48694b054506264b0b68060b4869464b0b68075bab6a786946052a5b164b150b140b1a05184b0a6306320612074baa5b4a1b461b4a0b460b4b073b652605274b164b154b1a3b1a0b150b140b1b671b251b051b731)) = box19941_19_gram78_run0 := by decide +kernel

private def box19941_19_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram78_run0.bind (run row19941Orientation.signs 32 0x8094906292719761613061b460b49184976484b064b063b0b680b6a7637560b48694b05184b064b0b680a6306520a0b460b48694b054506264b0b68060b4869464b0b68075ba))).map Grid.toRows)
private def box19941_19_gram78_run32 : Option (Grid 12) := box19941_19_gram78_run32Rows.map Grid.ofRows
private theorem box19941_19_gram78_run32_eq : (box19941_19_gram78_run0.bind (run row19941Orientation.signs 32 0x8094906292719761613061b460b49184976484b064b063b0b680b6a7637560b48694b05184b064b0b680a6306520a0b460b48694b054506264b0b68060b4869464b0b68075ba)) = box19941_19_gram78_run32 := by decide +kernel

private def box19941_19_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram78_run32.bind (run row19941Orientation.signs 3 0x809490629271))).map Grid.toRows)
private def box19941_19_gram78_run64 : Option (Grid 12) := box19941_19_gram78_run64Rows.map Grid.ofRows
private theorem box19941_19_gram78_run64_eq : (box19941_19_gram78_run32.bind (run row19941Orientation.signs 3 0x809490629271)) = box19941_19_gram78_run64 := by decide +kernel

private theorem box19941_19_gram78_run : box19941_19_gram77_left.bind (run row19941Orientation.signs 67 0x8094906292719761613061b460b49184976484b064b063b0b680b6a7637560b48694b05184b064b0b680a6306520a0b460b48694b054506264b0b68060b4869464b0b68075bab6a786946052a5b164b150b140b1a05184b0a6306320612074baa5b4a1b461b4a0b460b4b073b652605274b164b154b1a3b1a0b150b140b1b671b251b051b731) = box19941_19_gram78_run64 :=
  run_from_eq row19941Orientation.signs 32 35 0x8094906292719761613061b460b49184976484b064b063b0b680b6a7637560b48694b05184b064b0b680a6306520a0b460b48694b054506264b0b68060b4869464b0b68075bab6a786946052a5b164b150b140b1a05184b0a6306320612074baa5b4a1b461b4a0b460b4b073b652605274b164b154b1a3b1a0b150b140b1b671b251b051b731 box19941_19_gram78_run0_eq (run_from_eq row19941Orientation.signs 32 3 0x8094906292719761613061b460b49184976484b064b063b0b680b6a7637560b48694b05184b064b0b680a6306520a0b460b48694b054506264b0b68060b4869464b0b68075ba box19941_19_gram78_run32_eq (box19941_19_gram78_run64_eq))

def box19941_19_gram78 : Tree 12 := .close 67 0x8094906292719761613061b460b49184976484b064b063b0b680b6a7637560b48694b05184b064b0b680a6306520a0b460b48694b054506264b0b68060b4869464b0b68075bab6a786946052a5b164b150b140b1a05184b0a6306320612074baa5b4a1b461b4a0b460b4b073b652605274b164b154b1a3b1a0b150b140b1b671b251b051b731
private theorem box19941_19_gram78_checked : box19941_19_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram77_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram78_run (by decide +kernel)

private def box19941_19_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram77_right.bind (run row19941Orientation.signs 32 0x809490629271976161b0b630637561b460b49184b054506284b064b0b680b6a760b48694b05480a350626052a0b19781b051a05184b064b0b680a6306520b6a760b486949184a8b380a371835062605250b140b1b671a051a34184b064b0a630612075bab6a7a5b4a1b4a0b460b4a8b387b381b3b073b6526052a6b164b154b1a3b143b1a0b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_19_gram79_run0 : Option (Grid 12) := box19941_19_gram79_run0Rows.map Grid.ofRows
private theorem box19941_19_gram79_run0_eq : (box19941_19_gram77_right.bind (run row19941Orientation.signs 32 0x809490629271976161b0b630637561b460b49184b054506284b064b0b680b6a760b48694b05480a350626052a0b19781b051a05184b064b0b680a6306520b6a760b486949184a8b380a371835062605250b140b1b671a051a34184b064b0a630612075bab6a7a5b4a1b4a0b460b4a8b387b381b3b073b6526052a6b164b154b1a3b143b1a0b150b140b1b671b251b731b031)) = box19941_19_gram79_run0 := by decide +kernel

private def box19941_19_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram79_run0.bind (run row19941Orientation.signs 32 0x809490629271976161b0b630637561b460b49184b054506284b064b0b680b6a760b48694b05480a350626052a0b19781b051a05184b064b0b680a6306520b6a760b486949184a8b380a371835062605250b1))).map Grid.toRows)
private def box19941_19_gram79_run32 : Option (Grid 12) := box19941_19_gram79_run32Rows.map Grid.ofRows
private theorem box19941_19_gram79_run32_eq : (box19941_19_gram79_run0.bind (run row19941Orientation.signs 32 0x809490629271976161b0b630637561b460b49184b054506284b064b0b680b6a760b48694b05480a350626052a0b19781b051a05184b064b0b680a6306520b6a760b486949184a8b380a371835062605250b1)) = box19941_19_gram79_run32 := by decide +kernel

private def box19941_19_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram79_run32.bind (run row19941Orientation.signs 9 0x809490629271976161b0b630637561b460b4))).map Grid.toRows)
private def box19941_19_gram79_run64 : Option (Grid 12) := box19941_19_gram79_run64Rows.map Grid.ofRows
private theorem box19941_19_gram79_run64_eq : (box19941_19_gram79_run32.bind (run row19941Orientation.signs 9 0x809490629271976161b0b630637561b460b4)) = box19941_19_gram79_run64 := by decide +kernel

private theorem box19941_19_gram79_run : box19941_19_gram77_right.bind (run row19941Orientation.signs 73 0x809490629271976161b0b630637561b460b49184b054506284b064b0b680b6a760b48694b05480a350626052a0b19781b051a05184b064b0b680a6306520b6a760b486949184a8b380a371835062605250b140b1b671a051a34184b064b0a630612075bab6a7a5b4a1b4a0b460b4a8b387b381b3b073b6526052a6b164b154b1a3b143b1a0b150b140b1b671b251b731b031) = box19941_19_gram79_run64 :=
  run_from_eq row19941Orientation.signs 32 41 0x809490629271976161b0b630637561b460b49184b054506284b064b0b680b6a760b48694b05480a350626052a0b19781b051a05184b064b0b680a6306520b6a760b486949184a8b380a371835062605250b140b1b671a051a34184b064b0a630612075bab6a7a5b4a1b4a0b460b4a8b387b381b3b073b6526052a6b164b154b1a3b143b1a0b150b140b1b671b251b731b031 box19941_19_gram79_run0_eq (run_from_eq row19941Orientation.signs 32 9 0x809490629271976161b0b630637561b460b49184b054506284b064b0b680b6a760b48694b05480a350626052a0b19781b051a05184b064b0b680a6306520b6a760b486949184a8b380a371835062605250b1 box19941_19_gram79_run32_eq (box19941_19_gram79_run64_eq))

def box19941_19_gram79 : Tree 12 := .close 73 0x809490629271976161b0b630637561b460b49184b054506284b064b0b680b6a760b48694b05480a350626052a0b19781b051a05184b064b0b680a6306520b6a760b486949184a8b380a371835062605250b140b1b671a051a34184b064b0a630612075bab6a7a5b4a1b4a0b460b4a8b387b381b3b073b6526052a6b164b154b1a3b143b1a0b150b140b1b671b251b731b031
private theorem box19941_19_gram79_checked : box19941_19_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram77_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram79_run (by decide +kernel)

def box19941_19_gram77 : Tree 12 := .split 11 0x612061b460b464b1b671612060b4b671a051a1b440b1 1 11 (64028397061690) box19941_19_gram78 box19941_19_gram79
private theorem box19941_19_gram77_checked : box19941_19_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram73_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram77_run box19941_19_gram77_left_eq box19941_19_gram77_right_eq box19941_19_gram78_checked box19941_19_gram79_checked

def box19941_19_gram73 : Tree 12 := .split 14 0x605265326320b073605250b1708171838173b073708187b381b3b731 4 11 (35337628032460) box19941_19_gram74 box19941_19_gram77
private theorem box19941_19_gram73_checked : box19941_19_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram72_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram73_run box19941_19_gram73_left_eq box19941_19_gram73_right_eq box19941_19_gram74_checked box19941_19_gram77_checked

private def box19941_19_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram72_right.bind (run row19941Orientation.signs 32 0x6094908490626052653263519231903161b0b68060b486949384918481b321536052653243b1b67184b064b081b061b0b73063205310431080b3605270b150b140b1b671b031b073708181b3))).map Grid.toRows)
private def box19941_19_gram80_run0 : Option (Grid 12) := box19941_19_gram80_run0Rows.map Grid.ofRows
private theorem box19941_19_gram80_run0_eq : (box19941_19_gram72_right.bind (run row19941Orientation.signs 32 0x6094908490626052653263519231903161b0b68060b486949384918481b321536052653243b1b67184b064b081b061b0b73063205310431080b3605270b150b140b1b671b031b073708181b3)) = box19941_19_gram80_run0 := by decide +kernel

private def box19941_19_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram80_run0.bind (run row19941Orientation.signs 6 0x609490849062605265326351))).map Grid.toRows)
private def box19941_19_gram80_run32 : Option (Grid 12) := box19941_19_gram80_run32Rows.map Grid.ofRows
private theorem box19941_19_gram80_run32_eq : (box19941_19_gram80_run0.bind (run row19941Orientation.signs 6 0x609490849062605265326351)) = box19941_19_gram80_run32 := by decide +kernel

private theorem box19941_19_gram80_run : box19941_19_gram72_right.bind (run row19941Orientation.signs 38 0x6094908490626052653263519231903161b0b68060b486949384918481b321536052653243b1b67184b064b081b061b0b73063205310431080b3605270b150b140b1b671b031b073708181b3) = box19941_19_gram80_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x6094908490626052653263519231903161b0b68060b486949384918481b321536052653243b1b67184b064b081b061b0b73063205310431080b3605270b150b140b1b671b031b073708181b3 box19941_19_gram80_run0_eq (box19941_19_gram80_run32_eq)

def box19941_19_gram80 : Tree 12 := .close 38 0x6094908490626052653263519231903161b0b68060b486949384918481b321536052653243b1b67184b064b081b061b0b73063205310431080b3605270b150b140b1b671b031b073708181b3
private theorem box19941_19_gram80_checked : box19941_19_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram72_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram80_run (by decide +kernel)

def box19941_19_gram72 : Tree 12 := .split 4 0xb652b251b051b731 3 11 (-127148088925997) box19941_19_gram73 box19941_19_gram80
private theorem box19941_19_gram72_checked : box19941_19_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram68_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram72_run box19941_19_gram72_left_eq box19941_19_gram72_right_eq box19941_19_gram73_checked box19941_19_gram80_checked

def box19941_19_gram68 : Tree 12 := .split 0 0x0 1 11 (58290243255844) box19941_19_gram69 box19941_19_gram72
private theorem box19941_19_gram68_checked : box19941_19_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram67_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram68_run box19941_19_gram68_left_eq box19941_19_gram68_right_eq box19941_19_gram69_checked box19941_19_gram72_checked

private theorem box19941_19_gram81_run : box19941_19_gram67_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram67_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram67_right

private def box19941_19_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram67_right 0 0 1 11 (58290243255844) false).map Grid.toRows)
private def box19941_19_gram81_left : Option (Grid 12) := box19941_19_gram81_leftRows.map Grid.ofRows
private theorem box19941_19_gram81_left_eq : splitChild? row19941Orientation.signs box19941_19_gram67_right 0 0 1 11 (58290243255844) false = box19941_19_gram81_left := by decide +kernel

private def box19941_19_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram67_right 0 0 1 11 (58290243255844) true).map Grid.toRows)
private def box19941_19_gram81_right : Option (Grid 12) := box19941_19_gram81_rightRows.map Grid.ofRows
private theorem box19941_19_gram81_right_eq : splitChild? row19941Orientation.signs box19941_19_gram67_right 0 0 1 11 (58290243255844) true = box19941_19_gram81_right := by decide +kernel

private def box19941_19_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram81_left.bind (run row19941Orientation.signs 10 0xb073705175baa5b1a1b4b652b671b251b051b731))).map Grid.toRows)
private def box19941_19_gram82_run0 : Option (Grid 12) := box19941_19_gram82_run0Rows.map Grid.ofRows
private theorem box19941_19_gram82_run0_eq : (box19941_19_gram81_left.bind (run row19941Orientation.signs 10 0xb073705175baa5b1a1b4b652b671b251b051b731)) = box19941_19_gram82_run0 := by decide +kernel

private theorem box19941_19_gram82_run : box19941_19_gram81_left.bind (run row19941Orientation.signs 10 0xb073705175baa5b1a1b4b652b671b251b051b731) = box19941_19_gram82_run0 :=
  box19941_19_gram82_run0_eq

private def box19941_19_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram82_run0 0 0 3 11 (-127148088925997) false).map Grid.toRows)
private def box19941_19_gram82_left : Option (Grid 12) := box19941_19_gram82_leftRows.map Grid.ofRows
private theorem box19941_19_gram82_left_eq : splitChild? row19941Orientation.signs box19941_19_gram82_run0 0 0 3 11 (-127148088925997) false = box19941_19_gram82_left := by decide +kernel

private def box19941_19_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram82_run0 0 0 3 11 (-127148088925997) true).map Grid.toRows)
private def box19941_19_gram82_right : Option (Grid 12) := box19941_19_gram82_rightRows.map Grid.ofRows
private theorem box19941_19_gram82_right_eq : splitChild? row19941Orientation.signs box19941_19_gram82_run0 0 0 3 11 (-127148088925997) true = box19941_19_gram82_right := by decide +kernel

private def box19941_19_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram82_left.bind (run row19941Orientation.signs 32 0x605265b1b64064b160b140b1b6a1b05161b0b68061b4869450626052653264b160b1b6a1635161b0b68061b4869464b1b6a161b0b68061b4869460526532a6b1635164b061b0b680869460526532b67184b064b061b06320605250b140b1b031b0736532b6716571705171bab731))).map Grid.toRows)
private def box19941_19_gram83_run0 : Option (Grid 12) := box19941_19_gram83_run0Rows.map Grid.ofRows
private theorem box19941_19_gram83_run0_eq : (box19941_19_gram82_left.bind (run row19941Orientation.signs 32 0x605265b1b64064b160b140b1b6a1b05161b0b68061b4869450626052653264b160b1b6a1635161b0b68061b4869464b1b6a161b0b68061b4869460526532a6b1635164b061b0b680869460526532b67184b064b061b06320605250b140b1b031b0736532b6716571705171bab731)) = box19941_19_gram83_run0 := by decide +kernel

private def box19941_19_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram83_run0.bind (run row19941Orientation.signs 23 0x605265b1b64064b160b140b1b6a1b05161b0b68061b4869450626052653264b160b1b6a1635161b0b68061b48694))).map Grid.toRows)
private def box19941_19_gram83_run32 : Option (Grid 12) := box19941_19_gram83_run32Rows.map Grid.ofRows
private theorem box19941_19_gram83_run32_eq : (box19941_19_gram83_run0.bind (run row19941Orientation.signs 23 0x605265b1b64064b160b140b1b6a1b05161b0b68061b4869450626052653264b160b1b6a1635161b0b68061b48694)) = box19941_19_gram83_run32 := by decide +kernel

private theorem box19941_19_gram83_run : box19941_19_gram82_left.bind (run row19941Orientation.signs 55 0x605265b1b64064b160b140b1b6a1b05161b0b68061b4869450626052653264b160b1b6a1635161b0b68061b4869464b1b6a161b0b68061b4869460526532a6b1635164b061b0b680869460526532b67184b064b061b06320605250b140b1b031b0736532b6716571705171bab731) = box19941_19_gram83_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x605265b1b64064b160b140b1b6a1b05161b0b68061b4869450626052653264b160b1b6a1635161b0b68061b4869464b1b6a161b0b68061b4869460526532a6b1635164b061b0b680869460526532b67184b064b061b06320605250b140b1b031b0736532b6716571705171bab731 box19941_19_gram83_run0_eq (box19941_19_gram83_run32_eq)

def box19941_19_gram83 : Tree 12 := .close 55 0x605265b1b64064b160b140b1b6a1b05161b0b68061b4869450626052653264b160b1b6a1635161b0b68061b4869464b1b6a161b0b68061b4869460526532a6b1635164b061b0b680869460526532b67184b064b061b06320605250b140b1b031b0736532b6716571705171bab731
private theorem box19941_19_gram83_checked : box19941_19_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram82_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram83_run (by decide +kernel)

private def box19941_19_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram82_right.bind (run row19941Orientation.signs 22 0x653163b061b0b680b6408694b65260526532b671635184b064b061b0b730b21080b3605270b150b140b1b031))).map Grid.toRows)
private def box19941_19_gram84_run0 : Option (Grid 12) := box19941_19_gram84_run0Rows.map Grid.ofRows
private theorem box19941_19_gram84_run0_eq : (box19941_19_gram82_right.bind (run row19941Orientation.signs 22 0x653163b061b0b680b6408694b65260526532b671635184b064b061b0b730b21080b3605270b150b140b1b031)) = box19941_19_gram84_run0 := by decide +kernel

private theorem box19941_19_gram84_run : box19941_19_gram82_right.bind (run row19941Orientation.signs 22 0x653163b061b0b680b6408694b65260526532b671635184b064b061b0b730b21080b3605270b150b140b1b031) = box19941_19_gram84_run0 :=
  box19941_19_gram84_run0_eq

def box19941_19_gram84 : Tree 12 := .close 22 0x653163b061b0b680b6408694b65260526532b671635184b064b061b0b730b21080b3605270b150b140b1b031
private theorem box19941_19_gram84_checked : box19941_19_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram82_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram84_run (by decide +kernel)

def box19941_19_gram82 : Tree 12 := .split 10 0xb073705175baa5b1a1b4b652b671b251b051b731 3 11 (-127148088925997) box19941_19_gram83 box19941_19_gram84
private theorem box19941_19_gram82_checked : box19941_19_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram81_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram82_run box19941_19_gram82_left_eq box19941_19_gram82_right_eq box19941_19_gram83_checked box19941_19_gram84_checked

private def box19941_19_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram81_right.bind (run row19941Orientation.signs 23 0x6532b67163206120605250b17031b07370b1705175bab073a5b1705175ba71baa5b4a1b4b65254b1b251b051b731))).map Grid.toRows)
private def box19941_19_gram85_run0 : Option (Grid 12) := box19941_19_gram85_run0Rows.map Grid.ofRows
private theorem box19941_19_gram85_run0_eq : (box19941_19_gram81_right.bind (run row19941Orientation.signs 23 0x6532b67163206120605250b17031b07370b1705175bab073a5b1705175ba71baa5b4a1b4b65254b1b251b051b731)) = box19941_19_gram85_run0 := by decide +kernel

private theorem box19941_19_gram85_run : box19941_19_gram81_right.bind (run row19941Orientation.signs 23 0x6532b67163206120605250b17031b07370b1705175bab073a5b1705175ba71baa5b4a1b4b65254b1b251b051b731) = box19941_19_gram85_run0 :=
  box19941_19_gram85_run0_eq

private def box19941_19_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram85_run0 0 0 3 11 (-127148088925997) false).map Grid.toRows)
private def box19941_19_gram85_left : Option (Grid 12) := box19941_19_gram85_leftRows.map Grid.ofRows
private theorem box19941_19_gram85_left_eq : splitChild? row19941Orientation.signs box19941_19_gram85_run0 0 0 3 11 (-127148088925997) false = box19941_19_gram85_left := by decide +kernel

private def box19941_19_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram85_run0 0 0 3 11 (-127148088925997) true).map Grid.toRows)
private def box19941_19_gram85_right : Option (Grid 12) := box19941_19_gram85_rightRows.map Grid.ofRows
private theorem box19941_19_gram85_right_eq : splitChild? row19941Orientation.signs box19941_19_gram85_run0 0 0 3 11 (-127148088925997) true = box19941_19_gram85_right := by decide +kernel

private def box19941_19_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram85_left.bind (run row19941Orientation.signs 8 0x8173605250b174ba87b381b3b073b731))).map Grid.toRows)
private def box19941_19_gram86_run0 : Option (Grid 12) := box19941_19_gram86_run0Rows.map Grid.ofRows
private theorem box19941_19_gram86_run0_eq : (box19941_19_gram85_left.bind (run row19941Orientation.signs 8 0x8173605250b174ba87b381b3b073b731)) = box19941_19_gram86_run0 := by decide +kernel

private theorem box19941_19_gram86_run : box19941_19_gram85_left.bind (run row19941Orientation.signs 8 0x8173605250b174ba87b381b3b073b731) = box19941_19_gram86_run0 :=
  box19941_19_gram86_run0_eq

private def box19941_19_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram86_run0 0 0 4 11 (58290243255844) false).map Grid.toRows)
private def box19941_19_gram86_left : Option (Grid 12) := box19941_19_gram86_leftRows.map Grid.ofRows
private theorem box19941_19_gram86_left_eq : splitChild? row19941Orientation.signs box19941_19_gram86_run0 0 0 4 11 (58290243255844) false = box19941_19_gram86_left := by decide +kernel

private def box19941_19_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram86_run0 0 0 4 11 (58290243255844) true).map Grid.toRows)
private def box19941_19_gram86_right : Option (Grid 12) := box19941_19_gram86_rightRows.map Grid.ofRows
private theorem box19941_19_gram86_right_eq : splitChild? row19941Orientation.signs box19941_19_gram86_run0 0 0 4 11 (58290243255844) true = box19941_19_gram86_right := by decide +kernel

private def box19941_19_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram86_left.bind (run row19941Orientation.signs 14 0x61526532637061b460b464b1b671612060b4b671703171baa1b440b1))).map Grid.toRows)
private def box19941_19_gram87_run0 : Option (Grid 12) := box19941_19_gram87_run0Rows.map Grid.ofRows
private theorem box19941_19_gram87_run0_eq : (box19941_19_gram86_left.bind (run row19941Orientation.signs 14 0x61526532637061b460b464b1b671612060b4b671703171baa1b440b1)) = box19941_19_gram87_run0 := by decide +kernel

private theorem box19941_19_gram87_run : box19941_19_gram86_left.bind (run row19941Orientation.signs 14 0x61526532637061b460b464b1b671612060b4b671703171baa1b440b1) = box19941_19_gram87_run0 :=
  box19941_19_gram87_run0_eq

private def box19941_19_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram87_run0 0 0 1 11 (64028397061690) false).map Grid.toRows)
private def box19941_19_gram87_left : Option (Grid 12) := box19941_19_gram87_leftRows.map Grid.ofRows
private theorem box19941_19_gram87_left_eq : splitChild? row19941Orientation.signs box19941_19_gram87_run0 0 0 1 11 (64028397061690) false = box19941_19_gram87_left := by decide +kernel

private def box19941_19_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram87_run0 0 0 1 11 (64028397061690) true).map Grid.toRows)
private def box19941_19_gram87_right : Option (Grid 12) := box19941_19_gram87_rightRows.map Grid.ofRows
private theorem box19941_19_gram87_right_eq : splitChild? row19941Orientation.signs box19941_19_gram87_run0 0 0 1 11 (64028397061690) true = box19941_19_gram87_right := by decide +kernel

private def box19941_19_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram87_left.bind (run row19941Orientation.signs 32 0x80949062927197617261613061b460b491849764b654653264b1b6a184b0b68063706130637561b460b4869480736052653275b164b150b140b1b6a1b671703184b06370612075ba74ba71baa5b4a1b461b460b487b3b073a653b652605274b154b1a3b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_19_gram88_run0 : Option (Grid 12) := box19941_19_gram88_run0Rows.map Grid.ofRows
private theorem box19941_19_gram88_run0_eq : (box19941_19_gram87_left.bind (run row19941Orientation.signs 32 0x80949062927197617261613061b460b491849764b654653264b1b6a184b0b68063706130637561b460b4869480736052653275b164b150b140b1b6a1b671703184b06370612075ba74ba71baa5b4a1b461b460b487b3b073a653b652605274b154b1a3b150b140b1b671b251b051b731)) = box19941_19_gram88_run0 := by decide +kernel

private def box19941_19_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram88_run0.bind (run row19941Orientation.signs 24 0x80949062927197617261613061b460b491849764b654653264b1b6a184b0b68063706130637561b460b4869480736052))).map Grid.toRows)
private def box19941_19_gram88_run32 : Option (Grid 12) := box19941_19_gram88_run32Rows.map Grid.ofRows
private theorem box19941_19_gram88_run32_eq : (box19941_19_gram88_run0.bind (run row19941Orientation.signs 24 0x80949062927197617261613061b460b491849764b654653264b1b6a184b0b68063706130637561b460b4869480736052)) = box19941_19_gram88_run32 := by decide +kernel

private theorem box19941_19_gram88_run : box19941_19_gram87_left.bind (run row19941Orientation.signs 56 0x80949062927197617261613061b460b491849764b654653264b1b6a184b0b68063706130637561b460b4869480736052653275b164b150b140b1b6a1b671703184b06370612075ba74ba71baa5b4a1b461b460b487b3b073a653b652605274b154b1a3b150b140b1b671b251b051b731) = box19941_19_gram88_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x80949062927197617261613061b460b491849764b654653264b1b6a184b0b68063706130637561b460b4869480736052653275b164b150b140b1b6a1b671703184b06370612075ba74ba71baa5b4a1b461b460b487b3b073a653b652605274b154b1a3b150b140b1b671b251b051b731 box19941_19_gram88_run0_eq (box19941_19_gram88_run32_eq)

def box19941_19_gram88 : Tree 12 := .close 56 0x80949062927197617261613061b460b491849764b654653264b1b6a184b0b68063706130637561b460b4869480736052653275b164b150b140b1b6a1b671703184b06370612075ba74ba71baa5b4a1b461b460b487b3b073a653b652605274b154b1a3b150b140b1b671b251b051b731
private theorem box19941_19_gram88_checked : box19941_19_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram87_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram88_run (by decide +kernel)

private def box19941_19_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram87_right.bind (run row19941Orientation.signs 32 0x809490629271976172616130637561b460b491849764b6546052653275b150b184b064b074ba71bab6a7637581b3b0736052a6b175b174b154b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_19_gram89_run0 : Option (Grid 12) := box19941_19_gram89_run0Rows.map Grid.ofRows
private theorem box19941_19_gram89_run0_eq : (box19941_19_gram87_right.bind (run row19941Orientation.signs 32 0x809490629271976172616130637561b460b491849764b6546052653275b150b184b064b074ba71bab6a7637581b3b0736052a6b175b174b154b150b140b1b671b731b031)) = box19941_19_gram89_run0 := by decide +kernel

private def box19941_19_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram89_run0.bind (run row19941Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box19941_19_gram89_run32 : Option (Grid 12) := box19941_19_gram89_run32Rows.map Grid.ofRows
private theorem box19941_19_gram89_run32_eq : (box19941_19_gram89_run0.bind (run row19941Orientation.signs 2 0x80949062)) = box19941_19_gram89_run32 := by decide +kernel

private theorem box19941_19_gram89_run : box19941_19_gram87_right.bind (run row19941Orientation.signs 34 0x809490629271976172616130637561b460b491849764b6546052653275b150b184b064b074ba71bab6a7637581b3b0736052a6b175b174b154b150b140b1b671b731b031) = box19941_19_gram89_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x809490629271976172616130637561b460b491849764b6546052653275b150b184b064b074ba71bab6a7637581b3b0736052a6b175b174b154b150b140b1b671b731b031 box19941_19_gram89_run0_eq (box19941_19_gram89_run32_eq)

def box19941_19_gram89 : Tree 12 := .close 34 0x809490629271976172616130637561b460b491849764b6546052653275b150b184b064b074ba71bab6a7637581b3b0736052a6b175b174b154b150b140b1b671b731b031
private theorem box19941_19_gram89_checked : box19941_19_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram87_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram89_run (by decide +kernel)

def box19941_19_gram87 : Tree 12 := .split 14 0x61526532637061b460b464b1b671612060b4b671703171baa1b440b1 1 11 (64028397061690) box19941_19_gram88 box19941_19_gram89
private theorem box19941_19_gram87_checked : box19941_19_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram86_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram87_run box19941_19_gram87_left_eq box19941_19_gram87_right_eq box19941_19_gram88_checked box19941_19_gram89_checked

private def box19941_19_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram86_right.bind (run row19941Orientation.signs 4 0xb1a7a1b4b7a474b1))).map Grid.toRows)
private def box19941_19_gram90_run0 : Option (Grid 12) := box19941_19_gram90_run0Rows.map Grid.ofRows
private theorem box19941_19_gram90_run0_eq : (box19941_19_gram86_right.bind (run row19941Orientation.signs 4 0xb1a7a1b4b7a474b1)) = box19941_19_gram90_run0 := by decide +kernel

private theorem box19941_19_gram90_run : box19941_19_gram86_right.bind (run row19941Orientation.signs 4 0xb1a7a1b4b7a474b1) = box19941_19_gram90_run0 :=
  box19941_19_gram90_run0_eq

def box19941_19_gram90 : Tree 12 := .close 4 0xb1a7a1b4b7a474b1
private theorem box19941_19_gram90_checked : box19941_19_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram86_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram90_run (by decide +kernel)

def box19941_19_gram86 : Tree 12 := .split 8 0x8173605250b174ba87b381b3b073b731 4 11 (58290243255844) box19941_19_gram87 box19941_19_gram90
private theorem box19941_19_gram86_checked : box19941_19_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram85_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram86_run box19941_19_gram86_left_eq box19941_19_gram86_right_eq box19941_19_gram87_checked box19941_19_gram90_checked

private def box19941_19_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram85_right.bind (run row19941Orientation.signs 23 0x10535362635161b0b6806540321060b48694215360526532b67184b064b061b0b73063205310605250b140b1b031))).map Grid.toRows)
private def box19941_19_gram91_run0 : Option (Grid 12) := box19941_19_gram91_run0Rows.map Grid.ofRows
private theorem box19941_19_gram91_run0_eq : (box19941_19_gram85_right.bind (run row19941Orientation.signs 23 0x10535362635161b0b6806540321060b48694215360526532b67184b064b061b0b73063205310605250b140b1b031)) = box19941_19_gram91_run0 := by decide +kernel

private theorem box19941_19_gram91_run : box19941_19_gram85_right.bind (run row19941Orientation.signs 23 0x10535362635161b0b6806540321060b48694215360526532b67184b064b061b0b73063205310605250b140b1b031) = box19941_19_gram91_run0 :=
  box19941_19_gram91_run0_eq

def box19941_19_gram91 : Tree 12 := .close 23 0x10535362635161b0b6806540321060b48694215360526532b67184b064b061b0b73063205310605250b140b1b031
private theorem box19941_19_gram91_checked : box19941_19_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram85_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram91_run (by decide +kernel)

def box19941_19_gram85 : Tree 12 := .split 23 0x6532b67163206120605250b17031b07370b1705175bab073a5b1705175ba71baa5b4a1b4b65254b1b251b051b731 3 11 (-127148088925997) box19941_19_gram86 box19941_19_gram91
private theorem box19941_19_gram85_checked : box19941_19_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram81_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram85_run box19941_19_gram85_left_eq box19941_19_gram85_right_eq box19941_19_gram86_checked box19941_19_gram91_checked

def box19941_19_gram81 : Tree 12 := .split 0 0x0 1 11 (58290243255844) box19941_19_gram82 box19941_19_gram85
private theorem box19941_19_gram81_checked : box19941_19_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram67_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram81_run box19941_19_gram81_left_eq box19941_19_gram81_right_eq box19941_19_gram82_checked box19941_19_gram85_checked

def box19941_19_gram67 : Tree 12 := .split 2 0x708387b3 4 11 (46813935644152) box19941_19_gram68 box19941_19_gram81
theorem box19941_19_gram67_checked : box19941_19_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram45_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram67_run box19941_19_gram67_left_eq box19941_19_gram67_right_eq box19941_19_gram68_checked box19941_19_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
