module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

/-! # Gram checks for row 19941 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_21_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram81_left.bind (run row19941Orientation.signs 1 0xa9b4))).map Grid.toRows)
private def box19941_21_gram82_run0 : Option (Grid 12) := box19941_21_gram82_run0Rows.map Grid.ofRows
private theorem box19941_21_gram82_run0_eq : (box19941_21_gram81_left.bind (run row19941Orientation.signs 1 0xa9b4)) = box19941_21_gram82_run0 := by decide +kernel

private theorem box19941_21_gram82_run : box19941_21_gram81_left.bind (run row19941Orientation.signs 1 0xa9b4) = box19941_21_gram82_run0 :=
  box19941_21_gram82_run0_eq

private def box19941_21_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram82_run0 0 0 1 11 (59244553927812) false).map Grid.toRows)
private def box19941_21_gram82_left : Option (Grid 12) := box19941_21_gram82_leftRows.map Grid.ofRows
private theorem box19941_21_gram82_left_eq : splitChild? row19941Orientation.signs box19941_21_gram82_run0 0 0 1 11 (59244553927812) false = box19941_21_gram82_left := by decide +kernel

private def box19941_21_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram82_run0 0 0 1 11 (59244553927812) true).map Grid.toRows)
private def box19941_21_gram82_right : Option (Grid 12) := box19941_21_gram82_rightRows.map Grid.ofRows
private theorem box19941_21_gram82_right_eq : splitChild? row19941Orientation.signs box19941_21_gram82_run0 0 0 1 11 (59244553927812) true = box19941_21_gram82_right := by decide +kernel

private def box19941_21_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram82_left.bind (run row19941Orientation.signs 5 0x4351b65254b1b251b051))).map Grid.toRows)
private def box19941_21_gram83_run0 : Option (Grid 12) := box19941_21_gram83_run0Rows.map Grid.ofRows
private theorem box19941_21_gram83_run0_eq : (box19941_21_gram82_left.bind (run row19941Orientation.signs 5 0x4351b65254b1b251b051)) = box19941_21_gram83_run0 := by decide +kernel

private theorem box19941_21_gram83_run : box19941_21_gram82_left.bind (run row19941Orientation.signs 5 0x4351b65254b1b251b051) = box19941_21_gram83_run0 :=
  box19941_21_gram83_run0_eq

private def box19941_21_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram83_run0 0 0 3 11 (-127832457398718) false).map Grid.toRows)
private def box19941_21_gram83_left : Option (Grid 12) := box19941_21_gram83_leftRows.map Grid.ofRows
private theorem box19941_21_gram83_left_eq : splitChild? row19941Orientation.signs box19941_21_gram83_run0 0 0 3 11 (-127832457398718) false = box19941_21_gram83_left := by decide +kernel

private def box19941_21_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram83_run0 0 0 3 11 (-127832457398718) true).map Grid.toRows)
private def box19941_21_gram83_right : Option (Grid 12) := box19941_21_gram83_rightRows.map Grid.ofRows
private theorem box19941_21_gram83_right_eq : splitChild? row19941Orientation.signs box19941_21_gram83_run0 0 0 3 11 (-127832457398718) true = box19941_21_gram83_right := by decide +kernel

private def box19941_21_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram83_left.bind (run row19941Orientation.signs 32 0x60b4869421535062605265326351b05184b064b061b0b68060b486945062b652605265326351b251b05184b064b061b0b6802130321060b45062b652b251b05164b0b68060b4869421535062b652605265326351b25164b061b0b6802130321060b486942153b652605265326351b25164b061b0b6802130321086942153b652605265326351b25164b061b0b6802130321086942153b65260526532b671b251534164b061b021306320321021536052653243b1b671534184b061b063204310605250b140b1b6716571b0316120b073605270b150b1b073708187b381b3b731))).map Grid.toRows)
private def box19941_21_gram84_run0 : Option (Grid 12) := box19941_21_gram84_run0Rows.map Grid.ofRows
private theorem box19941_21_gram84_run0_eq : (box19941_21_gram83_left.bind (run row19941Orientation.signs 32 0x60b4869421535062605265326351b05184b064b061b0b68060b486945062b652605265326351b251b05184b064b061b0b6802130321060b45062b652b251b05164b0b68060b4869421535062b652605265326351b25164b061b0b6802130321060b486942153b652605265326351b25164b061b0b6802130321086942153b652605265326351b25164b061b0b6802130321086942153b65260526532b671b251534164b061b021306320321021536052653243b1b671534184b061b063204310605250b140b1b6716571b0316120b073605270b150b1b073708187b381b3b731)) = box19941_21_gram84_run0 := by decide +kernel

private def box19941_21_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram84_run0.bind (run row19941Orientation.signs 32 0x60b4869421535062605265326351b05184b064b061b0b68060b486945062b652605265326351b251b05184b064b061b0b6802130321060b45062b652b251b05164b0b68060b4869421535062b652605265326351b25164b061b0b6802130321060b486942153b652605265326351b25164b061b0b6802130321086942153b652605265326351b25164b061b0b6802130321086942153b65260526532b671b251))).map Grid.toRows)
private def box19941_21_gram84_run32 : Option (Grid 12) := box19941_21_gram84_run32Rows.map Grid.ofRows
private theorem box19941_21_gram84_run32_eq : (box19941_21_gram84_run0.bind (run row19941Orientation.signs 32 0x60b4869421535062605265326351b05184b064b061b0b68060b486945062b652605265326351b251b05184b064b061b0b6802130321060b45062b652b251b05164b0b68060b4869421535062b652605265326351b25164b061b0b6802130321060b486942153b652605265326351b25164b061b0b6802130321086942153b652605265326351b25164b061b0b6802130321086942153b65260526532b671b251)) = box19941_21_gram84_run32 := by decide +kernel

private def box19941_21_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram84_run32.bind (run row19941Orientation.signs 32 0x60b4869421535062605265326351b05184b064b061b0b68060b486945062b652605265326351b251b05184b064b061b0b6802130321060b45062b652b251b05164b0b68060b4869421535062b652605265326351b25164b061b0b68021303210))).map Grid.toRows)
private def box19941_21_gram84_run64 : Option (Grid 12) := box19941_21_gram84_run64Rows.map Grid.ofRows
private theorem box19941_21_gram84_run64_eq : (box19941_21_gram84_run32.bind (run row19941Orientation.signs 32 0x60b4869421535062605265326351b05184b064b061b0b68060b486945062b652605265326351b251b05184b064b061b0b6802130321060b45062b652b251b05164b0b68060b4869421535062b652605265326351b25164b061b0b68021303210)) = box19941_21_gram84_run64 := by decide +kernel

private def box19941_21_gram84_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram84_run64.bind (run row19941Orientation.signs 16 0x60b4869421535062605265326351b05184b064b061b0b68060b486945062b652))).map Grid.toRows)
private def box19941_21_gram84_run96 : Option (Grid 12) := box19941_21_gram84_run96Rows.map Grid.ofRows
private theorem box19941_21_gram84_run96_eq : (box19941_21_gram84_run64.bind (run row19941Orientation.signs 16 0x60b4869421535062605265326351b05184b064b061b0b68060b486945062b652)) = box19941_21_gram84_run96 := by decide +kernel

private theorem box19941_21_gram84_run : box19941_21_gram83_left.bind (run row19941Orientation.signs 112 0x60b4869421535062605265326351b05184b064b061b0b68060b486945062b652605265326351b251b05184b064b061b0b6802130321060b45062b652b251b05164b0b68060b4869421535062b652605265326351b25164b061b0b6802130321060b486942153b652605265326351b25164b061b0b6802130321086942153b652605265326351b25164b061b0b6802130321086942153b65260526532b671b251534164b061b021306320321021536052653243b1b671534184b061b063204310605250b140b1b6716571b0316120b073605270b150b1b073708187b381b3b731) = box19941_21_gram84_run96 :=
  run_from_eq row19941Orientation.signs 32 80 0x60b4869421535062605265326351b05184b064b061b0b68060b486945062b652605265326351b251b05184b064b061b0b6802130321060b45062b652b251b05164b0b68060b4869421535062b652605265326351b25164b061b0b6802130321060b486942153b652605265326351b25164b061b0b6802130321086942153b652605265326351b25164b061b0b6802130321086942153b65260526532b671b251534164b061b021306320321021536052653243b1b671534184b061b063204310605250b140b1b6716571b0316120b073605270b150b1b073708187b381b3b731 box19941_21_gram84_run0_eq (run_from_eq row19941Orientation.signs 32 48 0x60b4869421535062605265326351b05184b064b061b0b68060b486945062b652605265326351b251b05184b064b061b0b6802130321060b45062b652b251b05164b0b68060b4869421535062b652605265326351b25164b061b0b6802130321060b486942153b652605265326351b25164b061b0b6802130321086942153b652605265326351b25164b061b0b6802130321086942153b65260526532b671b251 box19941_21_gram84_run32_eq (run_from_eq row19941Orientation.signs 32 16 0x60b4869421535062605265326351b05184b064b061b0b68060b486945062b652605265326351b251b05184b064b061b0b6802130321060b45062b652b251b05164b0b68060b4869421535062b652605265326351b25164b061b0b68021303210 box19941_21_gram84_run64_eq (box19941_21_gram84_run96_eq)))

private def box19941_21_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram84_run96 0 0 4 11 (36381919437510) false).map Grid.toRows)
private def box19941_21_gram84_left : Option (Grid 12) := box19941_21_gram84_leftRows.map Grid.ofRows
private theorem box19941_21_gram84_left_eq : splitChild? row19941Orientation.signs box19941_21_gram84_run96 0 0 4 11 (36381919437510) false = box19941_21_gram84_left := by decide +kernel

private def box19941_21_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram84_run96 0 0 4 11 (36381919437510) true).map Grid.toRows)
private def box19941_21_gram84_right : Option (Grid 12) := box19941_21_gram84_rightRows.map Grid.ofRows
private theorem box19941_21_gram84_right_eq : splitChild? row19941Orientation.signs box19941_21_gram84_run96 0 0 4 11 (36381919437510) true = box19941_21_gram84_right := by decide +kernel

private def box19941_21_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram84_left.bind (run row19941Orientation.signs 29 0x8130809480b3906260526532b051923184b081b06350531093b860b49184b964b05480b35062b65254b1b251b05184b064b081b0b68021303210))).map Grid.toRows)
private def box19941_21_gram85_run0 : Option (Grid 12) := box19941_21_gram85_run0Rows.map Grid.ofRows
private theorem box19941_21_gram85_run0_eq : (box19941_21_gram84_left.bind (run row19941Orientation.signs 29 0x8130809480b3906260526532b051923184b081b06350531093b860b49184b964b05480b35062b65254b1b251b05184b064b081b0b68021303210)) = box19941_21_gram85_run0 := by decide +kernel

private theorem box19941_21_gram85_run : box19941_21_gram84_left.bind (run row19941Orientation.signs 29 0x8130809480b3906260526532b051923184b081b06350531093b860b49184b964b05480b35062b65254b1b251b05184b064b081b0b68021303210) = box19941_21_gram85_run0 :=
  box19941_21_gram85_run0_eq

def box19941_21_gram85 : Tree 12 := .close 29 0x8130809480b3906260526532b051923184b081b06350531093b860b49184b964b05480b35062b65254b1b251b05184b064b081b0b68021303210
private theorem box19941_21_gram85_checked : box19941_21_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram84_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram85_run (by decide +kernel)

private def box19941_21_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram84_right.bind (run row19941Orientation.signs 7 0x6052654060b4b054506254b140b1))).map Grid.toRows)
private def box19941_21_gram86_run0 : Option (Grid 12) := box19941_21_gram86_run0Rows.map Grid.ofRows
private theorem box19941_21_gram86_run0_eq : (box19941_21_gram84_right.bind (run row19941Orientation.signs 7 0x6052654060b4b054506254b140b1)) = box19941_21_gram86_run0 := by decide +kernel

private theorem box19941_21_gram86_run : box19941_21_gram84_right.bind (run row19941Orientation.signs 7 0x6052654060b4b054506254b140b1) = box19941_21_gram86_run0 :=
  box19941_21_gram86_run0_eq

def box19941_21_gram86 : Tree 12 := .close 7 0x6052654060b4b054506254b140b1
private theorem box19941_21_gram86_checked : box19941_21_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram84_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram86_run (by decide +kernel)

def box19941_21_gram84 : Tree 12 := .split 112 0x60b4869421535062605265326351b05184b064b061b0b68060b486945062b652605265326351b251b05184b064b061b0b6802130321060b45062b652b251b05164b0b68060b4869421535062b652605265326351b25164b061b0b6802130321060b486942153b652605265326351b25164b061b0b6802130321086942153b652605265326351b25164b061b0b6802130321086942153b65260526532b671b251534164b061b021306320321021536052653243b1b671534184b061b063204310605250b140b1b6716571b0316120b073605270b150b1b073708187b381b3b731 4 11 (36381919437510) box19941_21_gram85 box19941_21_gram86
private theorem box19941_21_gram84_checked : box19941_21_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram83_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram84_run box19941_21_gram84_left_eq box19941_21_gram84_right_eq box19941_21_gram85_checked box19941_21_gram86_checked

private def box19941_21_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram83_right.bind (run row19941Orientation.signs 24 0x65406530632054b3536260526532603250316320321021536052653264b153b140b1b6715341652050b4b04343b143ba))).map Grid.toRows)
private def box19941_21_gram87_run0 : Option (Grid 12) := box19941_21_gram87_run0Rows.map Grid.ofRows
private theorem box19941_21_gram87_run0_eq : (box19941_21_gram83_right.bind (run row19941Orientation.signs 24 0x65406530632054b3536260526532603250316320321021536052653264b153b140b1b6715341652050b4b04343b143ba)) = box19941_21_gram87_run0 := by decide +kernel

private theorem box19941_21_gram87_run : box19941_21_gram83_right.bind (run row19941Orientation.signs 24 0x65406530632054b3536260526532603250316320321021536052653264b153b140b1b6715341652050b4b04343b143ba) = box19941_21_gram87_run0 :=
  box19941_21_gram87_run0_eq

def box19941_21_gram87 : Tree 12 := .close 24 0x65406530632054b3536260526532603250316320321021536052653264b153b140b1b6715341652050b4b04343b143ba
private theorem box19941_21_gram87_checked : box19941_21_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram83_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram87_run (by decide +kernel)

def box19941_21_gram83 : Tree 12 := .split 5 0x4351b65254b1b251b051 3 11 (-127832457398718) box19941_21_gram84 box19941_21_gram87
private theorem box19941_21_gram83_checked : box19941_21_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram82_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram83_run box19941_21_gram83_left_eq box19941_21_gram83_right_eq box19941_21_gram84_checked box19941_21_gram87_checked

private def box19941_21_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram82_right.bind (run row19941Orientation.signs 9 0x7081435195a481b3b65254b1b251b051b731))).map Grid.toRows)
private def box19941_21_gram88_run0 : Option (Grid 12) := box19941_21_gram88_run0Rows.map Grid.ofRows
private theorem box19941_21_gram88_run0_eq : (box19941_21_gram82_right.bind (run row19941Orientation.signs 9 0x7081435195a481b3b65254b1b251b051b731)) = box19941_21_gram88_run0 := by decide +kernel

private theorem box19941_21_gram88_run : box19941_21_gram82_right.bind (run row19941Orientation.signs 9 0x7081435195a481b3b65254b1b251b051b731) = box19941_21_gram88_run0 :=
  box19941_21_gram88_run0_eq

private def box19941_21_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram88_run0 0 0 3 11 (-127832457398718) false).map Grid.toRows)
private def box19941_21_gram88_left : Option (Grid 12) := box19941_21_gram88_leftRows.map Grid.ofRows
private theorem box19941_21_gram88_left_eq : splitChild? row19941Orientation.signs box19941_21_gram88_run0 0 0 3 11 (-127832457398718) false = box19941_21_gram88_left := by decide +kernel

private def box19941_21_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram88_run0 0 0 3 11 (-127832457398718) true).map Grid.toRows)
private def box19941_21_gram88_right : Option (Grid 12) := box19941_21_gram88_rightRows.map Grid.ofRows
private theorem box19941_21_gram88_right_eq : splitChild? row19941Orientation.signs box19941_21_gram88_run0 0 0 3 11 (-127832457398718) true = box19941_21_gram88_right := by decide +kernel

private def box19941_21_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram88_left.bind (run row19941Orientation.signs 14 0x605265326520605250b160b471838173b073708187b381b3b671b731))).map Grid.toRows)
private def box19941_21_gram89_run0 : Option (Grid 12) := box19941_21_gram89_run0Rows.map Grid.ofRows
private theorem box19941_21_gram89_run0_eq : (box19941_21_gram88_left.bind (run row19941Orientation.signs 14 0x605265326520605250b160b471838173b073708187b381b3b671b731)) = box19941_21_gram89_run0 := by decide +kernel

private theorem box19941_21_gram89_run : box19941_21_gram88_left.bind (run row19941Orientation.signs 14 0x605265326520605250b160b471838173b073708187b381b3b671b731) = box19941_21_gram89_run0 :=
  box19941_21_gram89_run0_eq

private def box19941_21_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram89_run0 0 0 4 11 (36381919437510) false).map Grid.toRows)
private def box19941_21_gram89_left : Option (Grid 12) := box19941_21_gram89_leftRows.map Grid.ofRows
private theorem box19941_21_gram89_left_eq : splitChild? row19941Orientation.signs box19941_21_gram89_run0 0 0 4 11 (36381919437510) false = box19941_21_gram89_left := by decide +kernel

private def box19941_21_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram89_run0 0 0 4 11 (36381919437510) true).map Grid.toRows)
private def box19941_21_gram89_right : Option (Grid 12) := box19941_21_gram89_rightRows.map Grid.ofRows
private theorem box19941_21_gram89_right_eq : splitChild? row19941Orientation.signs box19941_21_gram89_run0 0 0 4 11 (36381919437510) true = box19941_21_gram89_right := by decide +kernel

private def box19941_21_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram89_left.bind (run row19941Orientation.signs 11 0x60b4b671a0514031612043baa2b5a5b4a1b443b164b0))).map Grid.toRows)
private def box19941_21_gram90_run0 : Option (Grid 12) := box19941_21_gram90_run0Rows.map Grid.ofRows
private theorem box19941_21_gram90_run0_eq : (box19941_21_gram89_left.bind (run row19941Orientation.signs 11 0x60b4b671a0514031612043baa2b5a5b4a1b443b164b0)) = box19941_21_gram90_run0 := by decide +kernel

private theorem box19941_21_gram90_run : box19941_21_gram89_left.bind (run row19941Orientation.signs 11 0x60b4b671a0514031612043baa2b5a5b4a1b443b164b0) = box19941_21_gram90_run0 :=
  box19941_21_gram90_run0_eq

private def box19941_21_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram90_run0 0 0 1 11 (64960212550387) false).map Grid.toRows)
private def box19941_21_gram90_left : Option (Grid 12) := box19941_21_gram90_leftRows.map Grid.ofRows
private theorem box19941_21_gram90_left_eq : splitChild? row19941Orientation.signs box19941_21_gram90_run0 0 0 1 11 (64960212550387) false = box19941_21_gram90_left := by decide +kernel

private def box19941_21_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram90_run0 0 0 1 11 (64960212550387) true).map Grid.toRows)
private def box19941_21_gram90_right : Option (Grid 12) := box19941_21_gram90_rightRows.map Grid.ofRows
private theorem box19941_21_gram90_right_eq : splitChild? row19941Orientation.signs box19941_21_gram90_run0 0 0 1 11 (64960212550387) true = box19941_21_gram90_right := by decide +kernel

private def box19941_21_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram90_left.bind (run row19941Orientation.signs 32 0x809480a39062923184b02130321093b860b49184a0b3b05184b064b0b680b940213080a390625062a0b1b0513210928660b4869482a3a2532153506284b064b0b680321060b4869480a3b652a0b1b671b251b051a0515341904184b064b021306120321043ba9184a8b321535062605250b140b1a341534184b0a5b4a1b460b4b073b65254b143b140b1b671b251b051b73164b061203210))).map Grid.toRows)
private def box19941_21_gram91_run0 : Option (Grid 12) := box19941_21_gram91_run0Rows.map Grid.ofRows
private theorem box19941_21_gram91_run0_eq : (box19941_21_gram90_left.bind (run row19941Orientation.signs 32 0x809480a39062923184b02130321093b860b49184a0b3b05184b064b0b680b940213080a390625062a0b1b0513210928660b4869482a3a2532153506284b064b0b680321060b4869480a3b652a0b1b671b251b051a0515341904184b064b021306120321043ba9184a8b321535062605250b140b1a341534184b0a5b4a1b460b4b073b65254b143b140b1b671b251b051b73164b061203210)) = box19941_21_gram91_run0 := by decide +kernel

private def box19941_21_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram91_run0.bind (run row19941Orientation.signs 32 0x809480a39062923184b02130321093b860b49184a0b3b05184b064b0b680b940213080a390625062a0b1b0513210928660b4869482a3a2532153506284b064b0b680321060b4869480a3b652a0b1b671b251b051a0515341))).map Grid.toRows)
private def box19941_21_gram91_run32 : Option (Grid 12) := box19941_21_gram91_run32Rows.map Grid.ofRows
private theorem box19941_21_gram91_run32_eq : (box19941_21_gram91_run0.bind (run row19941Orientation.signs 32 0x809480a39062923184b02130321093b860b49184a0b3b05184b064b0b680b940213080a390625062a0b1b0513210928660b4869482a3a2532153506284b064b0b680321060b4869480a3b652a0b1b671b251b051a0515341)) = box19941_21_gram91_run32 := by decide +kernel

private def box19941_21_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram91_run32.bind (run row19941Orientation.signs 12 0x809480a39062923184b02130321093b860b49184a0b3b051))).map Grid.toRows)
private def box19941_21_gram91_run64 : Option (Grid 12) := box19941_21_gram91_run64Rows.map Grid.ofRows
private theorem box19941_21_gram91_run64_eq : (box19941_21_gram91_run32.bind (run row19941Orientation.signs 12 0x809480a39062923184b02130321093b860b49184a0b3b051)) = box19941_21_gram91_run64 := by decide +kernel

private theorem box19941_21_gram91_run : box19941_21_gram90_left.bind (run row19941Orientation.signs 76 0x809480a39062923184b02130321093b860b49184a0b3b05184b064b0b680b940213080a390625062a0b1b0513210928660b4869482a3a2532153506284b064b0b680321060b4869480a3b652a0b1b671b251b051a0515341904184b064b021306120321043ba9184a8b321535062605250b140b1a341534184b0a5b4a1b460b4b073b65254b143b140b1b671b251b051b73164b061203210) = box19941_21_gram91_run64 :=
  run_from_eq row19941Orientation.signs 32 44 0x809480a39062923184b02130321093b860b49184a0b3b05184b064b0b680b940213080a390625062a0b1b0513210928660b4869482a3a2532153506284b064b0b680321060b4869480a3b652a0b1b671b251b051a0515341904184b064b021306120321043ba9184a8b321535062605250b140b1a341534184b0a5b4a1b460b4b073b65254b143b140b1b671b251b051b73164b061203210 box19941_21_gram91_run0_eq (run_from_eq row19941Orientation.signs 32 12 0x809480a39062923184b02130321093b860b49184a0b3b05184b064b0b680b940213080a390625062a0b1b0513210928660b4869482a3a2532153506284b064b0b680321060b4869480a3b652a0b1b671b251b051a0515341 box19941_21_gram91_run32_eq (box19941_21_gram91_run64_eq))

def box19941_21_gram91 : Tree 12 := .close 76 0x809480a39062923184b02130321093b860b49184a0b3b05184b064b0b680b940213080a390625062a0b1b0513210928660b4869482a3a2532153506284b064b0b680321060b4869480a3b652a0b1b671b251b051a0515341904184b064b021306120321043ba9184a8b321535062605250b140b1a341534184b0a5b4a1b460b4b073b65254b143b140b1b671b251b051b73164b061203210
private theorem box19941_21_gram91_checked : box19941_21_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram90_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram91_run (by decide +kernel)

private def box19941_21_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram90_right.bind (run row19941Orientation.signs 32 0x90849062605292b150b140b1b05184b08490b980b26560b49184908480a3b07390625062a051904184b064b0b680928660b486949184a8b3a1b3b7a382a380a3a253605250b1b671a051a3415341403184b064b0612043bab9a8b6a7a5b4a1b4a8b381b3a0b3b073605254b1a3b143b1a0b150b140b1b671a671b731b03161203210))).map Grid.toRows)
private def box19941_21_gram92_run0 : Option (Grid 12) := box19941_21_gram92_run0Rows.map Grid.ofRows
private theorem box19941_21_gram92_run0_eq : (box19941_21_gram90_right.bind (run row19941Orientation.signs 32 0x90849062605292b150b140b1b05184b08490b980b26560b49184908480a3b07390625062a051904184b064b0b680928660b486949184a8b3a1b3b7a382a380a3a253605250b1b671a051a3415341403184b064b0612043bab9a8b6a7a5b4a1b4a8b381b3a0b3b073605254b1a3b143b1a0b150b140b1b671a671b731b03161203210)) = box19941_21_gram92_run0 := by decide +kernel

private def box19941_21_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram92_run0.bind (run row19941Orientation.signs 32 0x90849062605292b150b140b1b05184b08490b980b26560b49184908480a3b07390625062a051904184b064b0b680928660b486949184a8b3a1b3b7a382a380a3a253))).map Grid.toRows)
private def box19941_21_gram92_run32 : Option (Grid 12) := box19941_21_gram92_run32Rows.map Grid.ofRows
private theorem box19941_21_gram92_run32_eq : (box19941_21_gram92_run0.bind (run row19941Orientation.signs 32 0x90849062605292b150b140b1b05184b08490b980b26560b49184908480a3b07390625062a051904184b064b0b680928660b486949184a8b3a1b3b7a382a380a3a253)) = box19941_21_gram92_run32 := by decide +kernel

private def box19941_21_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram92_run32.bind (run row19941Orientation.signs 1 0x9084))).map Grid.toRows)
private def box19941_21_gram92_run64 : Option (Grid 12) := box19941_21_gram92_run64Rows.map Grid.ofRows
private theorem box19941_21_gram92_run64_eq : (box19941_21_gram92_run32.bind (run row19941Orientation.signs 1 0x9084)) = box19941_21_gram92_run64 := by decide +kernel

private theorem box19941_21_gram92_run : box19941_21_gram90_right.bind (run row19941Orientation.signs 65 0x90849062605292b150b140b1b05184b08490b980b26560b49184908480a3b07390625062a051904184b064b0b680928660b486949184a8b3a1b3b7a382a380a3a253605250b1b671a051a3415341403184b064b0612043bab9a8b6a7a5b4a1b4a8b381b3a0b3b073605254b1a3b143b1a0b150b140b1b671a671b731b03161203210) = box19941_21_gram92_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0x90849062605292b150b140b1b05184b08490b980b26560b49184908480a3b07390625062a051904184b064b0b680928660b486949184a8b3a1b3b7a382a380a3a253605250b1b671a051a3415341403184b064b0612043bab9a8b6a7a5b4a1b4a8b381b3a0b3b073605254b1a3b143b1a0b150b140b1b671a671b731b03161203210 box19941_21_gram92_run0_eq (run_from_eq row19941Orientation.signs 32 1 0x90849062605292b150b140b1b05184b08490b980b26560b49184908480a3b07390625062a051904184b064b0b680928660b486949184a8b3a1b3b7a382a380a3a253 box19941_21_gram92_run32_eq (box19941_21_gram92_run64_eq))

def box19941_21_gram92 : Tree 12 := .close 65 0x90849062605292b150b140b1b05184b08490b980b26560b49184908480a3b07390625062a051904184b064b0b680928660b486949184a8b3a1b3b7a382a380a3a253605250b1b671a051a3415341403184b064b0612043bab9a8b6a7a5b4a1b4a8b381b3a0b3b073605254b1a3b143b1a0b150b140b1b671a671b731b03161203210
private theorem box19941_21_gram92_checked : box19941_21_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram90_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram92_run (by decide +kernel)

def box19941_21_gram90 : Tree 12 := .split 11 0x60b4b671a0514031612043baa2b5a5b4a1b443b164b0 1 11 (64960212550387) box19941_21_gram91 box19941_21_gram92
private theorem box19941_21_gram90_checked : box19941_21_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram89_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram90_run box19941_21_gram90_left_eq box19941_21_gram90_right_eq box19941_21_gram91_checked box19941_21_gram92_checked

private def box19941_21_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram89_right.bind (run row19941Orientation.signs 9 0x612060b4b671a0516120a1b461b464b140b1))).map Grid.toRows)
private def box19941_21_gram93_run0 : Option (Grid 12) := box19941_21_gram93_run0Rows.map Grid.ofRows
private theorem box19941_21_gram93_run0_eq : (box19941_21_gram89_right.bind (run row19941Orientation.signs 9 0x612060b4b671a0516120a1b461b464b140b1)) = box19941_21_gram93_run0 := by decide +kernel

private theorem box19941_21_gram93_run : box19941_21_gram89_right.bind (run row19941Orientation.signs 9 0x612060b4b671a0516120a1b461b464b140b1) = box19941_21_gram93_run0 :=
  box19941_21_gram93_run0_eq

private def box19941_21_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram93_run0 0 0 1 11 (64960212550387) false).map Grid.toRows)
private def box19941_21_gram93_left : Option (Grid 12) := box19941_21_gram93_leftRows.map Grid.ofRows
private theorem box19941_21_gram93_left_eq : splitChild? row19941Orientation.signs box19941_21_gram93_run0 0 0 1 11 (64960212550387) false = box19941_21_gram93_left := by decide +kernel

private def box19941_21_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram93_run0 0 0 1 11 (64960212550387) true).map Grid.toRows)
private def box19941_21_gram93_right : Option (Grid 12) := box19941_21_gram93_rightRows.map Grid.ofRows
private theorem box19941_21_gram93_right_eq : splitChild? row19941Orientation.signs box19941_21_gram93_run0 0 0 1 11 (64960212550387) true = box19941_21_gram93_right := by decide +kernel

private def box19941_21_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram93_left.bind (run row19941Orientation.signs 32 0x21b5b26561b460b480b39062506292b1b251b051b680b94021303210b6a7907621b5b26560b486949184908480b35062b05184b064b0b680a6306520a0b460b486945062b05184b064b0b680b6a760b4869450629781b051904184b064b0b680a630b6a7a0b460b4869491845062b05184b064b0b680a630a0b460b48694506264b1b051b6806120b6a761b460b48694506264b184b0b680a6306120b6a761b4a0b460b48694b05184b0b680a630a0b48694506264b1b0516120b6a761b460b4506264b1b671a05184b0a6306120b6a761b4a0b460b4605250b140b1b671a63063206120a0b460b487b3b073b6526052a5b1a3b1a0b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_21_gram94_run0 : Option (Grid 12) := box19941_21_gram94_run0Rows.map Grid.ofRows
private theorem box19941_21_gram94_run0_eq : (box19941_21_gram93_left.bind (run row19941Orientation.signs 32 0x21b5b26561b460b480b39062506292b1b251b051b680b94021303210b6a7907621b5b26560b486949184908480b35062b05184b064b0b680a6306520a0b460b486945062b05184b064b0b680b6a760b4869450629781b051904184b064b0b680a630b6a7a0b460b4869491845062b05184b064b0b680a630a0b460b48694506264b1b051b6806120b6a761b460b48694506264b184b0b680a6306120b6a761b4a0b460b48694b05184b0b680a630a0b48694506264b1b0516120b6a761b460b4506264b1b671a05184b0a6306120b6a761b4a0b460b4605250b140b1b671a63063206120a0b460b487b3b073b6526052a5b1a3b1a0b150b140b1b671b251b051b731)) = box19941_21_gram94_run0 := by decide +kernel

private def box19941_21_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram94_run0.bind (run row19941Orientation.signs 32 0x21b5b26561b460b480b39062506292b1b251b051b680b94021303210b6a7907621b5b26560b486949184908480b35062b05184b064b0b680a6306520a0b460b486945062b05184b064b0b680b6a760b4869450629781b051904184b064b0b680a630b6a7a0b460b4869491845062b05184b064b0b680a630a0b460b48694506264b1b051b6806120b6a761b460b48694506264b184b0b680a6306120b6a761b4a0b460b48694b05184b0b680a630a0b48694506264b1b0516120b6a761b460b45062))).map Grid.toRows)
private def box19941_21_gram94_run32 : Option (Grid 12) := box19941_21_gram94_run32Rows.map Grid.ofRows
private theorem box19941_21_gram94_run32_eq : (box19941_21_gram94_run0.bind (run row19941Orientation.signs 32 0x21b5b26561b460b480b39062506292b1b251b051b680b94021303210b6a7907621b5b26560b486949184908480b35062b05184b064b0b680a6306520a0b460b486945062b05184b064b0b680b6a760b4869450629781b051904184b064b0b680a630b6a7a0b460b4869491845062b05184b064b0b680a630a0b460b48694506264b1b051b6806120b6a761b460b48694506264b184b0b680a6306120b6a761b4a0b460b48694b05184b0b680a630a0b48694506264b1b0516120b6a761b460b45062)) = box19941_21_gram94_run32 := by decide +kernel

private def box19941_21_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram94_run32.bind (run row19941Orientation.signs 32 0x21b5b26561b460b480b39062506292b1b251b051b680b94021303210b6a7907621b5b26560b486949184908480b35062b05184b064b0b680a6306520a0b460b486945062b05184b064b0b680b6a760b4869450629781b051904184b064b0b680a630b6a7a0b460b4869491845062b05184b064b0b680a630a0b460b48694506264b1))).map Grid.toRows)
private def box19941_21_gram94_run64 : Option (Grid 12) := box19941_21_gram94_run64Rows.map Grid.ofRows
private theorem box19941_21_gram94_run64_eq : (box19941_21_gram94_run32.bind (run row19941Orientation.signs 32 0x21b5b26561b460b480b39062506292b1b251b051b680b94021303210b6a7907621b5b26560b486949184908480b35062b05184b064b0b680a6306520a0b460b486945062b05184b064b0b680b6a760b4869450629781b051904184b064b0b680a630b6a7a0b460b4869491845062b05184b064b0b680a630a0b460b48694506264b1)) = box19941_21_gram94_run64 := by decide +kernel

private def box19941_21_gram94_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram94_run64.bind (run row19941Orientation.signs 32 0x21b5b26561b460b480b39062506292b1b251b051b680b94021303210b6a7907621b5b26560b486949184908480b35062b05184b064b0b680a6306520a0b460b48694))).map Grid.toRows)
private def box19941_21_gram94_run96 : Option (Grid 12) := box19941_21_gram94_run96Rows.map Grid.ofRows
private theorem box19941_21_gram94_run96_eq : (box19941_21_gram94_run64.bind (run row19941Orientation.signs 32 0x21b5b26561b460b480b39062506292b1b251b051b680b94021303210b6a7907621b5b26560b486949184908480b35062b05184b064b0b680a6306520a0b460b48694)) = box19941_21_gram94_run96 := by decide +kernel

private def box19941_21_gram94_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram94_run96.bind (run row19941Orientation.signs 1 0x21b5))).map Grid.toRows)
private def box19941_21_gram94_run128 : Option (Grid 12) := box19941_21_gram94_run128Rows.map Grid.ofRows
private theorem box19941_21_gram94_run128_eq : (box19941_21_gram94_run96.bind (run row19941Orientation.signs 1 0x21b5)) = box19941_21_gram94_run128 := by decide +kernel

private theorem box19941_21_gram94_run : box19941_21_gram93_left.bind (run row19941Orientation.signs 129 0x21b5b26561b460b480b39062506292b1b251b051b680b94021303210b6a7907621b5b26560b486949184908480b35062b05184b064b0b680a6306520a0b460b486945062b05184b064b0b680b6a760b4869450629781b051904184b064b0b680a630b6a7a0b460b4869491845062b05184b064b0b680a630a0b460b48694506264b1b051b6806120b6a761b460b48694506264b184b0b680a6306120b6a761b4a0b460b48694b05184b0b680a630a0b48694506264b1b0516120b6a761b460b4506264b1b671a05184b0a6306120b6a761b4a0b460b4605250b140b1b671a63063206120a0b460b487b3b073b6526052a5b1a3b1a0b150b140b1b671b251b051b731) = box19941_21_gram94_run128 :=
  run_from_eq row19941Orientation.signs 32 97 0x21b5b26561b460b480b39062506292b1b251b051b680b94021303210b6a7907621b5b26560b486949184908480b35062b05184b064b0b680a6306520a0b460b486945062b05184b064b0b680b6a760b4869450629781b051904184b064b0b680a630b6a7a0b460b4869491845062b05184b064b0b680a630a0b460b48694506264b1b051b6806120b6a761b460b48694506264b184b0b680a6306120b6a761b4a0b460b48694b05184b0b680a630a0b48694506264b1b0516120b6a761b460b4506264b1b671a05184b0a6306120b6a761b4a0b460b4605250b140b1b671a63063206120a0b460b487b3b073b6526052a5b1a3b1a0b150b140b1b671b251b051b731 box19941_21_gram94_run0_eq (run_from_eq row19941Orientation.signs 32 65 0x21b5b26561b460b480b39062506292b1b251b051b680b94021303210b6a7907621b5b26560b486949184908480b35062b05184b064b0b680a6306520a0b460b486945062b05184b064b0b680b6a760b4869450629781b051904184b064b0b680a630b6a7a0b460b4869491845062b05184b064b0b680a630a0b460b48694506264b1b051b6806120b6a761b460b48694506264b184b0b680a6306120b6a761b4a0b460b48694b05184b0b680a630a0b48694506264b1b0516120b6a761b460b45062 box19941_21_gram94_run32_eq (run_from_eq row19941Orientation.signs 32 33 0x21b5b26561b460b480b39062506292b1b251b051b680b94021303210b6a7907621b5b26560b486949184908480b35062b05184b064b0b680a6306520a0b460b486945062b05184b064b0b680b6a760b4869450629781b051904184b064b0b680a630b6a7a0b460b4869491845062b05184b064b0b680a630a0b460b48694506264b1 box19941_21_gram94_run64_eq (run_from_eq row19941Orientation.signs 32 1 0x21b5b26561b460b480b39062506292b1b251b051b680b94021303210b6a7907621b5b26560b486949184908480b35062b05184b064b0b680a6306520a0b460b48694 box19941_21_gram94_run96_eq (box19941_21_gram94_run128_eq))))

private def box19941_21_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram94_run128 0 0 3 11 (-133548116021294) false).map Grid.toRows)
private def box19941_21_gram94_left : Option (Grid 12) := box19941_21_gram94_leftRows.map Grid.ofRows
private theorem box19941_21_gram94_left_eq : splitChild? row19941Orientation.signs box19941_21_gram94_run128 0 0 3 11 (-133548116021294) false = box19941_21_gram94_left := by decide +kernel

private def box19941_21_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram94_run128 0 0 3 11 (-133548116021294) true).map Grid.toRows)
private def box19941_21_gram94_right : Option (Grid 12) := box19941_21_gram94_rightRows.map Grid.ofRows
private theorem box19941_21_gram94_right_eq : splitChild? row19941Orientation.signs box19941_21_gram94_run128 0 0 3 11 (-133548116021294) true = box19941_21_gram94_right := by decide +kernel

private def box19941_21_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram94_left.bind (run row19941Orientation.signs 14 0x908480b3b073906292b1b251b051b73184b08490b980b94021303210))).map Grid.toRows)
private def box19941_21_gram95_run0 : Option (Grid 12) := box19941_21_gram95_run0Rows.map Grid.ofRows
private theorem box19941_21_gram95_run0_eq : (box19941_21_gram94_left.bind (run row19941Orientation.signs 14 0x908480b3b073906292b1b251b051b73184b08490b980b94021303210)) = box19941_21_gram95_run0 := by decide +kernel

private theorem box19941_21_gram95_run : box19941_21_gram94_left.bind (run row19941Orientation.signs 14 0x908480b3b073906292b1b251b051b73184b08490b980b94021303210) = box19941_21_gram95_run0 :=
  box19941_21_gram95_run0_eq

def box19941_21_gram95 : Tree 12 := .close 14 0x908480b3b073906292b1b251b051b73184b08490b980b94021303210
private theorem box19941_21_gram95_checked : box19941_21_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram94_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram95_run (by decide +kernel)

private def box19941_21_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram94_right.bind (run row19941Orientation.signs 5 0x506260b150b1b031b630))).map Grid.toRows)
private def box19941_21_gram96_run0 : Option (Grid 12) := box19941_21_gram96_run0Rows.map Grid.ofRows
private theorem box19941_21_gram96_run0_eq : (box19941_21_gram94_right.bind (run row19941Orientation.signs 5 0x506260b150b1b031b630)) = box19941_21_gram96_run0 := by decide +kernel

private theorem box19941_21_gram96_run : box19941_21_gram94_right.bind (run row19941Orientation.signs 5 0x506260b150b1b031b630) = box19941_21_gram96_run0 :=
  box19941_21_gram96_run0_eq

def box19941_21_gram96 : Tree 12 := .close 5 0x506260b150b1b031b630
private theorem box19941_21_gram96_checked : box19941_21_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram94_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram96_run (by decide +kernel)

def box19941_21_gram94 : Tree 12 := .split 129 0x21b5b26561b460b480b39062506292b1b251b051b680b94021303210b6a7907621b5b26560b486949184908480b35062b05184b064b0b680a6306520a0b460b486945062b05184b064b0b680b6a760b4869450629781b051904184b064b0b680a630b6a7a0b460b4869491845062b05184b064b0b680a630a0b460b48694506264b1b051b6806120b6a761b460b48694506264b184b0b680a6306120b6a761b4a0b460b48694b05184b0b680a630a0b48694506264b1b0516120b6a761b460b4506264b1b671a05184b0a6306120b6a761b4a0b460b4605250b140b1b671a63063206120a0b460b487b3b073b6526052a5b1a3b1a0b150b140b1b671b251b051b731 3 11 (-133548116021294) box19941_21_gram95 box19941_21_gram96
private theorem box19941_21_gram94_checked : box19941_21_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram93_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram94_run box19941_21_gram94_left_eq box19941_21_gram94_right_eq box19941_21_gram95_checked box19941_21_gram96_checked

private def box19941_21_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram93_right.bind (run row19941Orientation.signs 32 0x809490629271976172616180726061b460b48694918480a3978184b064b0b680b6a786949184a8b380a37183605250b140b1a051a34184b064b0a6306320b6a7a5b4a1b4a0b4a8b387b381b3b0736052a6b1a3b143b1a0b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_21_gram97_run0 : Option (Grid 12) := box19941_21_gram97_run0Rows.map Grid.ofRows
private theorem box19941_21_gram97_run0_eq : (box19941_21_gram93_right.bind (run row19941Orientation.signs 32 0x809490629271976172616180726061b460b48694918480a3978184b064b0b680b6a786949184a8b380a37183605250b140b1a051a34184b064b0a6306320b6a7a5b4a1b4a0b4a8b387b381b3b0736052a6b1a3b143b1a0b150b140b1b671b731b031)) = box19941_21_gram97_run0 := by decide +kernel

private def box19941_21_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram97_run0.bind (run row19941Orientation.signs 17 0x809490629271976172616180726061b460b48694918480a3978184b064b0b680b6a7))).map Grid.toRows)
private def box19941_21_gram97_run32 : Option (Grid 12) := box19941_21_gram97_run32Rows.map Grid.ofRows
private theorem box19941_21_gram97_run32_eq : (box19941_21_gram97_run0.bind (run row19941Orientation.signs 17 0x809490629271976172616180726061b460b48694918480a3978184b064b0b680b6a7)) = box19941_21_gram97_run32 := by decide +kernel

private theorem box19941_21_gram97_run : box19941_21_gram93_right.bind (run row19941Orientation.signs 49 0x809490629271976172616180726061b460b48694918480a3978184b064b0b680b6a786949184a8b380a37183605250b140b1a051a34184b064b0a6306320b6a7a5b4a1b4a0b4a8b387b381b3b0736052a6b1a3b143b1a0b150b140b1b671b731b031) = box19941_21_gram97_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x809490629271976172616180726061b460b48694918480a3978184b064b0b680b6a786949184a8b380a37183605250b140b1a051a34184b064b0a6306320b6a7a5b4a1b4a0b4a8b387b381b3b0736052a6b1a3b143b1a0b150b140b1b671b731b031 box19941_21_gram97_run0_eq (box19941_21_gram97_run32_eq)

def box19941_21_gram97 : Tree 12 := .close 49 0x809490629271976172616180726061b460b48694918480a3978184b064b0b680b6a786949184a8b380a37183605250b140b1a051a34184b064b0a6306320b6a7a5b4a1b4a0b4a8b387b381b3b0736052a6b1a3b143b1a0b150b140b1b671b731b031
private theorem box19941_21_gram97_checked : box19941_21_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram93_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram97_run (by decide +kernel)

def box19941_21_gram93 : Tree 12 := .split 9 0x612060b4b671a0516120a1b461b464b140b1 1 11 (64960212550387) box19941_21_gram94 box19941_21_gram97
private theorem box19941_21_gram93_checked : box19941_21_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram89_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram93_run box19941_21_gram93_left_eq box19941_21_gram93_right_eq box19941_21_gram94_checked box19941_21_gram97_checked

def box19941_21_gram89 : Tree 12 := .split 14 0x605265326520605250b160b471838173b073708187b381b3b671b731 4 11 (36381919437510) box19941_21_gram90 box19941_21_gram93
private theorem box19941_21_gram89_checked : box19941_21_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram88_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram89_run box19941_21_gram89_left_eq box19941_21_gram89_right_eq box19941_21_gram90_checked box19941_21_gram93_checked

private def box19941_21_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram88_right.bind (run row19941Orientation.signs 32 0x80949062923193b860b4b680b940907660b4869490849753954360526532b67195715341904164b061b0632032109384918421536052653243b1b67184b0b730652063205310431080b370b150b140b1b0318173b073605270b150b1708187b381b3b073))).map Grid.toRows)
private def box19941_21_gram98_run0 : Option (Grid 12) := box19941_21_gram98_run0Rows.map Grid.ofRows
private theorem box19941_21_gram98_run0_eq : (box19941_21_gram88_right.bind (run row19941Orientation.signs 32 0x80949062923193b860b4b680b940907660b4869490849753954360526532b67195715341904164b061b0632032109384918421536052653243b1b67184b0b730652063205310431080b370b150b140b1b0318173b073605270b150b1708187b381b3b073)) = box19941_21_gram98_run0 := by decide +kernel

private def box19941_21_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram98_run0.bind (run row19941Orientation.signs 18 0x80949062923193b860b4b680b940907660b4869490849753954360526532b67195715341))).map Grid.toRows)
private def box19941_21_gram98_run32 : Option (Grid 12) := box19941_21_gram98_run32Rows.map Grid.ofRows
private theorem box19941_21_gram98_run32_eq : (box19941_21_gram98_run0.bind (run row19941Orientation.signs 18 0x80949062923193b860b4b680b940907660b4869490849753954360526532b67195715341)) = box19941_21_gram98_run32 := by decide +kernel

private theorem box19941_21_gram98_run : box19941_21_gram88_right.bind (run row19941Orientation.signs 50 0x80949062923193b860b4b680b940907660b4869490849753954360526532b67195715341904164b061b0632032109384918421536052653243b1b67184b0b730652063205310431080b370b150b140b1b0318173b073605270b150b1708187b381b3b073) = box19941_21_gram98_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x80949062923193b860b4b680b940907660b4869490849753954360526532b67195715341904164b061b0632032109384918421536052653243b1b67184b0b730652063205310431080b370b150b140b1b0318173b073605270b150b1708187b381b3b073 box19941_21_gram98_run0_eq (box19941_21_gram98_run32_eq)

def box19941_21_gram98 : Tree 12 := .close 50 0x80949062923193b860b4b680b940907660b4869490849753954360526532b67195715341904164b061b0632032109384918421536052653243b1b67184b0b730652063205310431080b370b150b140b1b0318173b073605270b150b1708187b381b3b073
private theorem box19941_21_gram98_checked : box19941_21_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram88_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram98_run (by decide +kernel)

def box19941_21_gram88 : Tree 12 := .split 9 0x7081435195a481b3b65254b1b251b051b731 3 11 (-127832457398718) box19941_21_gram89 box19941_21_gram98
private theorem box19941_21_gram88_checked : box19941_21_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram82_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram88_run box19941_21_gram88_left_eq box19941_21_gram88_right_eq box19941_21_gram89_checked box19941_21_gram98_checked

def box19941_21_gram82 : Tree 12 := .split 1 0xa9b4 1 11 (59244553927812) box19941_21_gram83 box19941_21_gram88
theorem box19941_21_gram82_checked : box19941_21_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram81_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram82_run box19941_21_gram82_left_eq box19941_21_gram82_right_eq box19941_21_gram83_checked box19941_21_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
