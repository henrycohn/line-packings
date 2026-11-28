module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box12.Bounds

/-! # Gram checks for row 29715 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29715_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram0_left.bind (run row29715Orientation.signs 1 0x2140))).map Grid.toRows)
private def box29715_12_gram1_run0 : Option (Grid 12) := box29715_12_gram1_run0Rows.map Grid.ofRows
private theorem box29715_12_gram1_run0_eq : (box29715_12_gram0_left.bind (run row29715Orientation.signs 1 0x2140)) = box29715_12_gram1_run0 := by decide +kernel

private theorem box29715_12_gram1_run : box29715_12_gram0_left.bind (run row29715Orientation.signs 1 0x2140) = box29715_12_gram1_run0 :=
  box29715_12_gram1_run0_eq

private def box29715_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram1_run0 0 0 1 2 (82918521853639) false).map Grid.toRows)
private def box29715_12_gram1_left : Option (Grid 12) := box29715_12_gram1_leftRows.map Grid.ofRows
private theorem box29715_12_gram1_left_eq : splitChild? row29715Orientation.signs box29715_12_gram1_run0 0 0 1 2 (82918521853639) false = box29715_12_gram1_left := by decide +kernel

private def box29715_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram1_run0 0 0 1 2 (82918521853639) true).map Grid.toRows)
private def box29715_12_gram1_right : Option (Grid 12) := box29715_12_gram1_rightRows.map Grid.ofRows
private theorem box29715_12_gram1_right_eq : splitChild? row29715Orientation.signs box29715_12_gram1_run0 0 0 1 2 (82918521853639) true = box29715_12_gram1_right := by decide +kernel

private def box29715_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram1_left.bind (run row29715Orientation.signs 1 0x4251))).map Grid.toRows)
private def box29715_12_gram2_run0 : Option (Grid 12) := box29715_12_gram2_run0Rows.map Grid.ofRows
private theorem box29715_12_gram2_run0_eq : (box29715_12_gram1_left.bind (run row29715Orientation.signs 1 0x4251)) = box29715_12_gram2_run0 := by decide +kernel

private theorem box29715_12_gram2_run : box29715_12_gram1_left.bind (run row29715Orientation.signs 1 0x4251) = box29715_12_gram2_run0 :=
  box29715_12_gram2_run0_eq

private def box29715_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram2_run0 0 0 2 4 (-136752216233693) false).map Grid.toRows)
private def box29715_12_gram2_left : Option (Grid 12) := box29715_12_gram2_leftRows.map Grid.ofRows
private theorem box29715_12_gram2_left_eq : splitChild? row29715Orientation.signs box29715_12_gram2_run0 0 0 2 4 (-136752216233693) false = box29715_12_gram2_left := by decide +kernel

private def box29715_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram2_run0 0 0 2 4 (-136752216233693) true).map Grid.toRows)
private def box29715_12_gram2_right : Option (Grid 12) := box29715_12_gram2_rightRows.map Grid.ofRows
private theorem box29715_12_gram2_right_eq : splitChild? row29715Orientation.signs box29715_12_gram2_run0 0 0 2 4 (-136752216233693) true = box29715_12_gram2_right := by decide +kernel

private def box29715_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram2_left.bind (run row29715Orientation.signs 5 0x50216142604250425241))).map Grid.toRows)
private def box29715_12_gram3_run0 : Option (Grid 12) := box29715_12_gram3_run0Rows.map Grid.ofRows
private theorem box29715_12_gram3_run0_eq : (box29715_12_gram2_left.bind (run row29715Orientation.signs 5 0x50216142604250425241)) = box29715_12_gram3_run0 := by decide +kernel

private theorem box29715_12_gram3_run : box29715_12_gram2_left.bind (run row29715Orientation.signs 5 0x50216142604250425241) = box29715_12_gram3_run0 :=
  box29715_12_gram3_run0_eq

private def box29715_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram3_run0 0 0 1 2 (55300406977983) false).map Grid.toRows)
private def box29715_12_gram3_left : Option (Grid 12) := box29715_12_gram3_leftRows.map Grid.ofRows
private theorem box29715_12_gram3_left_eq : splitChild? row29715Orientation.signs box29715_12_gram3_run0 0 0 1 2 (55300406977983) false = box29715_12_gram3_left := by decide +kernel

private def box29715_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram3_run0 0 0 1 2 (55300406977983) true).map Grid.toRows)
private def box29715_12_gram3_right : Option (Grid 12) := box29715_12_gram3_rightRows.map Grid.ofRows
private theorem box29715_12_gram3_right_eq : splitChild? row29715Orientation.signs box29715_12_gram3_run0 0 0 1 2 (55300406977983) true = box29715_12_gram3_right := by decide +kernel

private def box29715_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram3_left.bind (run row29715Orientation.signs 1 0x5241))).map Grid.toRows)
private def box29715_12_gram4_run0 : Option (Grid 12) := box29715_12_gram4_run0Rows.map Grid.ofRows
private theorem box29715_12_gram4_run0_eq : (box29715_12_gram3_left.bind (run row29715Orientation.signs 1 0x5241)) = box29715_12_gram4_run0 := by decide +kernel

private theorem box29715_12_gram4_run : box29715_12_gram3_left.bind (run row29715Orientation.signs 1 0x5241) = box29715_12_gram4_run0 :=
  box29715_12_gram4_run0_eq

private def box29715_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram4_run0 0 0 1 2 (41491349540155) false).map Grid.toRows)
private def box29715_12_gram4_left : Option (Grid 12) := box29715_12_gram4_leftRows.map Grid.ofRows
private theorem box29715_12_gram4_left_eq : splitChild? row29715Orientation.signs box29715_12_gram4_run0 0 0 1 2 (41491349540155) false = box29715_12_gram4_left := by decide +kernel

private def box29715_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram4_run0 0 0 1 2 (41491349540155) true).map Grid.toRows)
private def box29715_12_gram4_right : Option (Grid 12) := box29715_12_gram4_rightRows.map Grid.ofRows
private theorem box29715_12_gram4_right_eq : splitChild? row29715Orientation.signs box29715_12_gram4_run0 0 0 1 2 (41491349540155) true = box29715_12_gram4_right := by decide +kernel

private def box29715_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram4_left.bind (run row29715Orientation.signs 32 0x73ba83b963978375b36597ba73ba6397b365b7a0a97097ba73ba6397b36590737062b7a0a97097ba73ba6397b3659073765373827062b7819781b8218521b7a0a97097ba73ba83b963978375b3659073765373827062715290b1b891b7819781b7a0a97097ba73ba83b963978375b3657584815497a39073765373827062b7819781b2818521b7a0a97073ba83b963978375b365907397637653738270627152b891b78173ba83b963978375758481549763765373827152b891b7819781b82185218321b021902173ba83b97584815497a3a9527152b891b781b2819281b82195218521a275758481547352715290b1b8918521b365b06575848154852153215021631073a5b265b165768481549782718285728742928142515241852161203210))).map Grid.toRows)
private def box29715_12_gram5_run0 : Option (Grid 12) := box29715_12_gram5_run0Rows.map Grid.ofRows
private theorem box29715_12_gram5_run0_eq : (box29715_12_gram4_left.bind (run row29715Orientation.signs 32 0x73ba83b963978375b36597ba73ba6397b365b7a0a97097ba73ba6397b36590737062b7a0a97097ba73ba6397b3659073765373827062b7819781b8218521b7a0a97097ba73ba83b963978375b3659073765373827062715290b1b891b7819781b7a0a97097ba73ba83b963978375b3657584815497a39073765373827062b7819781b2818521b7a0a97073ba83b963978375b365907397637653738270627152b891b78173ba83b963978375758481549763765373827152b891b7819781b82185218321b021902173ba83b97584815497a3a9527152b891b781b2819281b82195218521a275758481547352715290b1b8918521b365b06575848154852153215021631073a5b265b165768481549782718285728742928142515241852161203210)) = box29715_12_gram5_run0 := by decide +kernel

private def box29715_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram5_run0.bind (run row29715Orientation.signs 32 0x73ba83b963978375b36597ba73ba6397b365b7a0a97097ba73ba6397b36590737062b7a0a97097ba73ba6397b3659073765373827062b7819781b8218521b7a0a97097ba73ba83b963978375b3659073765373827062715290b1b891b7819781b7a0a97097ba73ba83b963978375b3657584815497a39073765373827062b7819781b2818521b7a0a97073ba83b963978375b365907397637653738270627152b891b78173ba83b963978375758481549763765373827152b891b7819781b82185218321b021902173ba83b97584815497a3a9527152b891b781b2819281b8219521))).map Grid.toRows)
private def box29715_12_gram5_run32 : Option (Grid 12) := box29715_12_gram5_run32Rows.map Grid.ofRows
private theorem box29715_12_gram5_run32_eq : (box29715_12_gram5_run0.bind (run row29715Orientation.signs 32 0x73ba83b963978375b36597ba73ba6397b365b7a0a97097ba73ba6397b36590737062b7a0a97097ba73ba6397b3659073765373827062b7819781b8218521b7a0a97097ba73ba83b963978375b3659073765373827062715290b1b891b7819781b7a0a97097ba73ba83b963978375b3657584815497a39073765373827062b7819781b2818521b7a0a97073ba83b963978375b365907397637653738270627152b891b78173ba83b963978375758481549763765373827152b891b7819781b82185218321b021902173ba83b97584815497a3a9527152b891b781b2819281b8219521)) = box29715_12_gram5_run32 := by decide +kernel

private def box29715_12_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram5_run32.bind (run row29715Orientation.signs 32 0x73ba83b963978375b36597ba73ba6397b365b7a0a97097ba73ba6397b36590737062b7a0a97097ba73ba6397b3659073765373827062b7819781b8218521b7a0a97097ba73ba83b963978375b3659073765373827062715290b1b891b7819781b7a0a97097ba73ba83b963978375b3657584815497a39073765373827062b7819781b2818521b7a0a97073ba83b963978375b365907397637653738270627152b891))).map Grid.toRows)
private def box29715_12_gram5_run64 : Option (Grid 12) := box29715_12_gram5_run64Rows.map Grid.ofRows
private theorem box29715_12_gram5_run64_eq : (box29715_12_gram5_run32.bind (run row29715Orientation.signs 32 0x73ba83b963978375b36597ba73ba6397b365b7a0a97097ba73ba6397b36590737062b7a0a97097ba73ba6397b3659073765373827062b7819781b8218521b7a0a97097ba73ba83b963978375b3659073765373827062715290b1b891b7819781b7a0a97097ba73ba83b963978375b3657584815497a39073765373827062b7819781b2818521b7a0a97073ba83b963978375b365907397637653738270627152b891)) = box29715_12_gram5_run64 := by decide +kernel

private def box29715_12_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram5_run64.bind (run row29715Orientation.signs 32 0x73ba83b963978375b36597ba73ba6397b365b7a0a97097ba73ba6397b36590737062b7a0a97097ba73ba6397b3659073765373827062b7819781b8218521b7a0a97097ba73ba83b963978375b3659073765373827062715290b1b891b7819781b7a0))).map Grid.toRows)
private def box29715_12_gram5_run96 : Option (Grid 12) := box29715_12_gram5_run96Rows.map Grid.ofRows
private theorem box29715_12_gram5_run96_eq : (box29715_12_gram5_run64.bind (run row29715Orientation.signs 32 0x73ba83b963978375b36597ba73ba6397b365b7a0a97097ba73ba6397b36590737062b7a0a97097ba73ba6397b3659073765373827062b7819781b8218521b7a0a97097ba73ba83b963978375b3659073765373827062715290b1b891b7819781b7a0)) = box29715_12_gram5_run96 := by decide +kernel

private def box29715_12_gram5_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram5_run96.bind (run row29715Orientation.signs 17 0x73ba83b963978375b36597ba73ba6397b365b7a0a97097ba73ba6397b36590737062))).map Grid.toRows)
private def box29715_12_gram5_run128 : Option (Grid 12) := box29715_12_gram5_run128Rows.map Grid.ofRows
private theorem box29715_12_gram5_run128_eq : (box29715_12_gram5_run96.bind (run row29715Orientation.signs 17 0x73ba83b963978375b36597ba73ba6397b365b7a0a97097ba73ba6397b36590737062)) = box29715_12_gram5_run128 := by decide +kernel

private theorem box29715_12_gram5_run : box29715_12_gram4_left.bind (run row29715Orientation.signs 145 0x73ba83b963978375b36597ba73ba6397b365b7a0a97097ba73ba6397b36590737062b7a0a97097ba73ba6397b3659073765373827062b7819781b8218521b7a0a97097ba73ba83b963978375b3659073765373827062715290b1b891b7819781b7a0a97097ba73ba83b963978375b3657584815497a39073765373827062b7819781b2818521b7a0a97073ba83b963978375b365907397637653738270627152b891b78173ba83b963978375758481549763765373827152b891b7819781b82185218321b021902173ba83b97584815497a3a9527152b891b781b2819281b82195218521a275758481547352715290b1b8918521b365b06575848154852153215021631073a5b265b165768481549782718285728742928142515241852161203210) = box29715_12_gram5_run128 :=
  run_from_eq row29715Orientation.signs 32 113 0x73ba83b963978375b36597ba73ba6397b365b7a0a97097ba73ba6397b36590737062b7a0a97097ba73ba6397b3659073765373827062b7819781b8218521b7a0a97097ba73ba83b963978375b3659073765373827062715290b1b891b7819781b7a0a97097ba73ba83b963978375b3657584815497a39073765373827062b7819781b2818521b7a0a97073ba83b963978375b365907397637653738270627152b891b78173ba83b963978375758481549763765373827152b891b7819781b82185218321b021902173ba83b97584815497a3a9527152b891b781b2819281b82195218521a275758481547352715290b1b8918521b365b06575848154852153215021631073a5b265b165768481549782718285728742928142515241852161203210 box29715_12_gram5_run0_eq (run_from_eq row29715Orientation.signs 32 81 0x73ba83b963978375b36597ba73ba6397b365b7a0a97097ba73ba6397b36590737062b7a0a97097ba73ba6397b3659073765373827062b7819781b8218521b7a0a97097ba73ba83b963978375b3659073765373827062715290b1b891b7819781b7a0a97097ba73ba83b963978375b3657584815497a39073765373827062b7819781b2818521b7a0a97073ba83b963978375b365907397637653738270627152b891b78173ba83b963978375758481549763765373827152b891b7819781b82185218321b021902173ba83b97584815497a3a9527152b891b781b2819281b8219521 box29715_12_gram5_run32_eq (run_from_eq row29715Orientation.signs 32 49 0x73ba83b963978375b36597ba73ba6397b365b7a0a97097ba73ba6397b36590737062b7a0a97097ba73ba6397b3659073765373827062b7819781b8218521b7a0a97097ba73ba83b963978375b3659073765373827062715290b1b891b7819781b7a0a97097ba73ba83b963978375b3657584815497a39073765373827062b7819781b2818521b7a0a97073ba83b963978375b365907397637653738270627152b891 box29715_12_gram5_run64_eq (run_from_eq row29715Orientation.signs 32 17 0x73ba83b963978375b36597ba73ba6397b365b7a0a97097ba73ba6397b36590737062b7a0a97097ba73ba6397b3659073765373827062b7819781b8218521b7a0a97097ba73ba83b963978375b3659073765373827062715290b1b891b7819781b7a0 box29715_12_gram5_run96_eq (box29715_12_gram5_run128_eq))))

private def box29715_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram5_run128 0 0 2 4 (-144444612498825) false).map Grid.toRows)
private def box29715_12_gram5_left : Option (Grid 12) := box29715_12_gram5_leftRows.map Grid.ofRows
private theorem box29715_12_gram5_left_eq : splitChild? row29715Orientation.signs box29715_12_gram5_run128 0 0 2 4 (-144444612498825) false = box29715_12_gram5_left := by decide +kernel

private def box29715_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram5_run128 0 0 2 4 (-144444612498825) true).map Grid.toRows)
private def box29715_12_gram5_right : Option (Grid 12) := box29715_12_gram5_rightRows.map Grid.ofRows
private theorem box29715_12_gram5_right_eq : splitChild? row29715Orientation.signs box29715_12_gram5_run128 0 0 2 4 (-144444612498825) true = box29715_12_gram5_right := by decide +kernel

private def box29715_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram5_left.bind (run row29715Orientation.signs 30 0x839696b583757584867395739763738285729781952185215321631073ba83b983753275b3657584b793978273827182857287427642614260425241))).map Grid.toRows)
private def box29715_12_gram6_run0 : Option (Grid 12) := box29715_12_gram6_run0Rows.map Grid.ofRows
private theorem box29715_12_gram6_run0_eq : (box29715_12_gram5_left.bind (run row29715Orientation.signs 30 0x839696b583757584867395739763738285729781952185215321631073ba83b983753275b3657584b793978273827182857287427642614260425241)) = box29715_12_gram6_run0 := by decide +kernel

private theorem box29715_12_gram6_run : box29715_12_gram5_left.bind (run row29715Orientation.signs 30 0x839696b583757584867395739763738285729781952185215321631073ba83b983753275b3657584b793978273827182857287427642614260425241) = box29715_12_gram6_run0 :=
  box29715_12_gram6_run0_eq

def box29715_12_gram6 : Tree 12 := .close 30 0x839696b583757584867395739763738285729781952185215321631073ba83b983753275b3657584b793978273827182857287427642614260425241
private theorem box29715_12_gram6_checked : box29715_12_gram6.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box29715_12_gram6_run (by decide +kernel)

private def box29715_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram5_right.bind (run row29715Orientation.signs 32 0xb387839696b5b365b7a38673957397637382b8919781952173ba83b9b397639783753275b36575848154b7a397a3b7937382913297819281b8218521b32173ba83b9638783753275b36576847584815473827182857287427142))).map Grid.toRows)
private def box29715_12_gram7_run0 : Option (Grid 12) := box29715_12_gram7_run0Rows.map Grid.ofRows
private theorem box29715_12_gram7_run0_eq : (box29715_12_gram5_right.bind (run row29715Orientation.signs 32 0xb387839696b5b365b7a38673957397637382b8919781952173ba83b9b397639783753275b36575848154b7a397a3b7937382913297819281b8218521b32173ba83b9638783753275b36576847584815473827182857287427142)) = box29715_12_gram7_run0 := by decide +kernel

private def box29715_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram7_run0.bind (run row29715Orientation.signs 13 0xb387839696b5b365b7a38673957397637382b8919781952173ba))).map Grid.toRows)
private def box29715_12_gram7_run32 : Option (Grid 12) := box29715_12_gram7_run32Rows.map Grid.ofRows
private theorem box29715_12_gram7_run32_eq : (box29715_12_gram7_run0.bind (run row29715Orientation.signs 13 0xb387839696b5b365b7a38673957397637382b8919781952173ba)) = box29715_12_gram7_run32 := by decide +kernel

private theorem box29715_12_gram7_run : box29715_12_gram5_right.bind (run row29715Orientation.signs 45 0xb387839696b5b365b7a38673957397637382b8919781952173ba83b9b397639783753275b36575848154b7a397a3b7937382913297819281b8218521b32173ba83b9638783753275b36576847584815473827182857287427142) = box29715_12_gram7_run32 :=
  run_from_eq row29715Orientation.signs 32 13 0xb387839696b5b365b7a38673957397637382b8919781952173ba83b9b397639783753275b36575848154b7a397a3b7937382913297819281b8218521b32173ba83b9638783753275b36576847584815473827182857287427142 box29715_12_gram7_run0_eq (box29715_12_gram7_run32_eq)

def box29715_12_gram7 : Tree 12 := .close 45 0xb387839696b5b365b7a38673957397637382b8919781952173ba83b9b397639783753275b36575848154b7a397a3b7937382913297819281b8218521b32173ba83b9638783753275b36576847584815473827182857287427142
private theorem box29715_12_gram7_checked : box29715_12_gram7.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box29715_12_gram7_run (by decide +kernel)

def box29715_12_gram5 : Tree 12 := .split 145 0x73ba83b963978375b36597ba73ba6397b365b7a0a97097ba73ba6397b36590737062b7a0a97097ba73ba6397b3659073765373827062b7819781b8218521b7a0a97097ba73ba83b963978375b3659073765373827062715290b1b891b7819781b7a0a97097ba73ba83b963978375b3657584815497a39073765373827062b7819781b2818521b7a0a97073ba83b963978375b365907397637653738270627152b891b78173ba83b963978375758481549763765373827152b891b7819781b82185218321b021902173ba83b97584815497a3a9527152b891b781b2819281b82195218521a275758481547352715290b1b8918521b365b06575848154852153215021631073a5b265b165768481549782718285728742928142515241852161203210 2 4 (-144444612498825) box29715_12_gram6 box29715_12_gram7
private theorem box29715_12_gram5_checked : box29715_12_gram5.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box29715_12_gram5_run box29715_12_gram5_left_eq box29715_12_gram5_right_eq box29715_12_gram6_checked box29715_12_gram7_checked

private def box29715_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram4_right.bind (run row29715Orientation.signs 9 0x715475a37182735271528742524153213210))).map Grid.toRows)
private def box29715_12_gram8_run0 : Option (Grid 12) := box29715_12_gram8_run0Rows.map Grid.ofRows
private theorem box29715_12_gram8_run0_eq : (box29715_12_gram4_right.bind (run row29715Orientation.signs 9 0x715475a37182735271528742524153213210)) = box29715_12_gram8_run0 := by decide +kernel

private theorem box29715_12_gram8_run : box29715_12_gram4_right.bind (run row29715Orientation.signs 9 0x715475a37182735271528742524153213210) = box29715_12_gram8_run0 :=
  box29715_12_gram8_run0_eq

def box29715_12_gram8 : Tree 12 := .close 9 0x715475a37182735271528742524153213210
private theorem box29715_12_gram8_checked : box29715_12_gram8.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box29715_12_gram8_run (by decide +kernel)

def box29715_12_gram4 : Tree 12 := .split 1 0x5241 1 2 (41491349540155) box29715_12_gram5 box29715_12_gram8
private theorem box29715_12_gram4_checked : box29715_12_gram4.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box29715_12_gram4_run box29715_12_gram4_left_eq box29715_12_gram4_right_eq box29715_12_gram5_checked box29715_12_gram8_checked

private def box29715_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram3_right.bind (run row29715Orientation.signs 2 0x54215210))).map Grid.toRows)
private def box29715_12_gram9_run0 : Option (Grid 12) := box29715_12_gram9_run0Rows.map Grid.ofRows
private theorem box29715_12_gram9_run0_eq : (box29715_12_gram3_right.bind (run row29715Orientation.signs 2 0x54215210)) = box29715_12_gram9_run0 := by decide +kernel

private theorem box29715_12_gram9_run : box29715_12_gram3_right.bind (run row29715Orientation.signs 2 0x54215210) = box29715_12_gram9_run0 :=
  box29715_12_gram9_run0_eq

def box29715_12_gram9 : Tree 12 := .close 2 0x54215210
private theorem box29715_12_gram9_checked : box29715_12_gram9.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box29715_12_gram9_run (by decide +kernel)

def box29715_12_gram3 : Tree 12 := .split 5 0x50216142604250425241 1 2 (55300406977983) box29715_12_gram4 box29715_12_gram9
private theorem box29715_12_gram3_checked : box29715_12_gram3.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box29715_12_gram3_run box29715_12_gram3_left_eq box29715_12_gram3_right_eq box29715_12_gram4_checked box29715_12_gram9_checked

private theorem box29715_12_gram10_run : box29715_12_gram2_right.bind (run row29715Orientation.signs 0 0x0) = box29715_12_gram2_right :=
  run_from_zero row29715Orientation.signs 0 box29715_12_gram2_right

private def box29715_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram2_right 0 0 1 2 (55300406977983) false).map Grid.toRows)
private def box29715_12_gram10_left : Option (Grid 12) := box29715_12_gram10_leftRows.map Grid.ofRows
private theorem box29715_12_gram10_left_eq : splitChild? row29715Orientation.signs box29715_12_gram2_right 0 0 1 2 (55300406977983) false = box29715_12_gram10_left := by decide +kernel

private def box29715_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram2_right 0 0 1 2 (55300406977983) true).map Grid.toRows)
private def box29715_12_gram10_right : Option (Grid 12) := box29715_12_gram10_rightRows.map Grid.ofRows
private theorem box29715_12_gram10_right_eq : splitChild? row29715Orientation.signs box29715_12_gram2_right 0 0 1 2 (55300406977983) true = box29715_12_gram10_right := by decide +kernel

private theorem box29715_12_gram11_run : box29715_12_gram10_left.bind (run row29715Orientation.signs 0 0x0) = box29715_12_gram10_left :=
  run_from_zero row29715Orientation.signs 0 box29715_12_gram10_left

private def box29715_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram10_left 0 0 2 4 (-122441325630904) false).map Grid.toRows)
private def box29715_12_gram11_left : Option (Grid 12) := box29715_12_gram11_leftRows.map Grid.ofRows
private theorem box29715_12_gram11_left_eq : splitChild? row29715Orientation.signs box29715_12_gram10_left 0 0 2 4 (-122441325630904) false = box29715_12_gram11_left := by decide +kernel

private def box29715_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram10_left 0 0 2 4 (-122441325630904) true).map Grid.toRows)
private def box29715_12_gram11_right : Option (Grid 12) := box29715_12_gram11_rightRows.map Grid.ofRows
private theorem box29715_12_gram11_right_eq : splitChild? row29715Orientation.signs box29715_12_gram10_left 0 0 2 4 (-122441325630904) true = box29715_12_gram11_right := by decide +kernel

private def box29715_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram11_left.bind (run row29715Orientation.signs 2 0x71828742))).map Grid.toRows)
private def box29715_12_gram12_run0 : Option (Grid 12) := box29715_12_gram12_run0Rows.map Grid.ofRows
private theorem box29715_12_gram12_run0_eq : (box29715_12_gram11_left.bind (run row29715Orientation.signs 2 0x71828742)) = box29715_12_gram12_run0 := by decide +kernel

private theorem box29715_12_gram12_run : box29715_12_gram11_left.bind (run row29715Orientation.signs 2 0x71828742) = box29715_12_gram12_run0 :=
  box29715_12_gram12_run0_eq

private def box29715_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram12_run0 0 0 1 2 (41491349540155) false).map Grid.toRows)
private def box29715_12_gram12_left : Option (Grid 12) := box29715_12_gram12_leftRows.map Grid.ofRows
private theorem box29715_12_gram12_left_eq : splitChild? row29715Orientation.signs box29715_12_gram12_run0 0 0 1 2 (41491349540155) false = box29715_12_gram12_left := by decide +kernel

private def box29715_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram12_run0 0 0 1 2 (41491349540155) true).map Grid.toRows)
private def box29715_12_gram12_right : Option (Grid 12) := box29715_12_gram12_rightRows.map Grid.ofRows
private theorem box29715_12_gram12_right_eq : splitChild? row29715Orientation.signs box29715_12_gram12_run0 0 0 1 2 (41491349540155) true = box29715_12_gram12_right := by decide +kernel

private def box29715_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram12_left.bind (run row29715Orientation.signs 32 0x52b6b26581747182b891b28152b6b265b1658174619271829132b891b281928152b6b265b1658174619271829132b891b281928152b6b1658174619271829132b891b28192819132b8919281b16581746192718291329281b78481749132b8917182438192818321b26581747142524161203210))).map Grid.toRows)
private def box29715_12_gram13_run0 : Option (Grid 12) := box29715_12_gram13_run0Rows.map Grid.ofRows
private theorem box29715_12_gram13_run0_eq : (box29715_12_gram12_left.bind (run row29715Orientation.signs 32 0x52b6b26581747182b891b28152b6b265b1658174619271829132b891b281928152b6b265b1658174619271829132b891b281928152b6b1658174619271829132b891b28192819132b8919281b16581746192718291329281b78481749132b8917182438192818321b26581747142524161203210)) = box29715_12_gram13_run0 := by decide +kernel

private def box29715_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram13_run0.bind (run row29715Orientation.signs 26 0x52b6b26581747182b891b28152b6b265b1658174619271829132b891b281928152b6b265b1658174619271829132b891b2819281))).map Grid.toRows)
private def box29715_12_gram13_run32 : Option (Grid 12) := box29715_12_gram13_run32Rows.map Grid.ofRows
private theorem box29715_12_gram13_run32_eq : (box29715_12_gram13_run0.bind (run row29715Orientation.signs 26 0x52b6b26581747182b891b28152b6b265b1658174619271829132b891b281928152b6b265b1658174619271829132b891b2819281)) = box29715_12_gram13_run32 := by decide +kernel

private theorem box29715_12_gram13_run : box29715_12_gram12_left.bind (run row29715Orientation.signs 58 0x52b6b26581747182b891b28152b6b265b1658174619271829132b891b281928152b6b265b1658174619271829132b891b281928152b6b1658174619271829132b891b28192819132b8919281b16581746192718291329281b78481749132b8917182438192818321b26581747142524161203210) = box29715_12_gram13_run32 :=
  run_from_eq row29715Orientation.signs 32 26 0x52b6b26581747182b891b28152b6b265b1658174619271829132b891b281928152b6b265b1658174619271829132b891b281928152b6b1658174619271829132b891b28192819132b8919281b16581746192718291329281b78481749132b8917182438192818321b26581747142524161203210 box29715_12_gram13_run0_eq (box29715_12_gram13_run32_eq)

private def box29715_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram13_run32 0 0 2 4 (-129596770932299) false).map Grid.toRows)
private def box29715_12_gram13_left : Option (Grid 12) := box29715_12_gram13_leftRows.map Grid.ofRows
private theorem box29715_12_gram13_left_eq : splitChild? row29715Orientation.signs box29715_12_gram13_run32 0 0 2 4 (-129596770932299) false = box29715_12_gram13_left := by decide +kernel

private def box29715_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram13_run32 0 0 2 4 (-129596770932299) true).map Grid.toRows)
private def box29715_12_gram13_right : Option (Grid 12) := box29715_12_gram13_rightRows.map Grid.ofRows
private theorem box29715_12_gram13_right_eq : splitChild? row29715Orientation.signs box29715_12_gram13_run32 0 0 2 4 (-129596770932299) true = box29715_12_gram13_right := by decide +kernel

private def box29715_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram13_left.bind (run row29715Orientation.signs 32 0x2096908696b5967386739573907380739763769263927382708280b1b891978192813281b8219521532183709730632073ba32ba83b9b39752b6a275b365b265b1657584817463926192738271827082b0629062913280b1b891b7819781b2819281b82185215321b7a0634097ba73ba639752b68396b265b16581747653619271827082b062913280b1b891b291b7819781928140515021b7a097ba73ba52b6a975b365b265b16575848174619271827082a952913280b1b891b291b7819281952185215321b7a063406120a275b16576848174619297827182b0628742714280426042928140514321b0215021))).map Grid.toRows)
private def box29715_12_gram14_run0 : Option (Grid 12) := box29715_12_gram14_run0Rows.map Grid.ofRows
private theorem box29715_12_gram14_run0_eq : (box29715_12_gram13_left.bind (run row29715Orientation.signs 32 0x2096908696b5967386739573907380739763769263927382708280b1b891978192813281b8219521532183709730632073ba32ba83b9b39752b6a275b365b265b1657584817463926192738271827082b0629062913280b1b891b7819781b2819281b82185215321b7a0634097ba73ba639752b68396b265b16581747653619271827082b062913280b1b891b291b7819781928140515021b7a097ba73ba52b6a975b365b265b16575848174619271827082a952913280b1b891b291b7819281952185215321b7a063406120a275b16576848174619297827182b0628742714280426042928140514321b0215021)) = box29715_12_gram14_run0 := by decide +kernel

private def box29715_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram14_run0.bind (run row29715Orientation.signs 32 0x2096908696b5967386739573907380739763769263927382708280b1b891978192813281b8219521532183709730632073ba32ba83b9b39752b6a275b365b265b1657584817463926192738271827082b0629062913280b1b891b7819781b2819281b82185215321b7a0634097ba73ba639752b68396b265b16581747653619271827082b062913280b1b891b291b7819781928140515021b7a097ba73ba52b6a975b365b265b165758481746192))).map Grid.toRows)
private def box29715_12_gram14_run32 : Option (Grid 12) := box29715_12_gram14_run32Rows.map Grid.ofRows
private theorem box29715_12_gram14_run32_eq : (box29715_12_gram14_run0.bind (run row29715Orientation.signs 32 0x2096908696b5967386739573907380739763769263927382708280b1b891978192813281b8219521532183709730632073ba32ba83b9b39752b6a275b365b265b1657584817463926192738271827082b0629062913280b1b891b7819781b2819281b82185215321b7a0634097ba73ba639752b68396b265b16581747653619271827082b062913280b1b891b291b7819781928140515021b7a097ba73ba52b6a975b365b265b165758481746192)) = box29715_12_gram14_run32 := by decide +kernel

private def box29715_12_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram14_run32.bind (run row29715Orientation.signs 32 0x2096908696b5967386739573907380739763769263927382708280b1b891978192813281b8219521532183709730632073ba32ba83b9b39752b6a275b365b265b1657584817463926192738271827082b0629062913280b1b891b7819781b2819281b82185215321b7a0634097ba))).map Grid.toRows)
private def box29715_12_gram14_run64 : Option (Grid 12) := box29715_12_gram14_run64Rows.map Grid.ofRows
private theorem box29715_12_gram14_run64_eq : (box29715_12_gram14_run32.bind (run row29715Orientation.signs 32 0x2096908696b5967386739573907380739763769263927382708280b1b891978192813281b8219521532183709730632073ba32ba83b9b39752b6a275b365b265b1657584817463926192738271827082b0629062913280b1b891b7819781b2819281b82185215321b7a0634097ba)) = box29715_12_gram14_run64 := by decide +kernel

private def box29715_12_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram14_run64.bind (run row29715Orientation.signs 23 0x2096908696b5967386739573907380739763769263927382708280b1b891978192813281b8219521532183709730))).map Grid.toRows)
private def box29715_12_gram14_run96 : Option (Grid 12) := box29715_12_gram14_run96Rows.map Grid.ofRows
private theorem box29715_12_gram14_run96_eq : (box29715_12_gram14_run64.bind (run row29715Orientation.signs 23 0x2096908696b5967386739573907380739763769263927382708280b1b891978192813281b8219521532183709730)) = box29715_12_gram14_run96 := by decide +kernel

private theorem box29715_12_gram14_run : box29715_12_gram13_left.bind (run row29715Orientation.signs 119 0x2096908696b5967386739573907380739763769263927382708280b1b891978192813281b8219521532183709730632073ba32ba83b9b39752b6a275b365b265b1657584817463926192738271827082b0629062913280b1b891b7819781b2819281b82185215321b7a0634097ba73ba639752b68396b265b16581747653619271827082b062913280b1b891b291b7819781928140515021b7a097ba73ba52b6a975b365b265b16575848174619271827082a952913280b1b891b291b7819281952185215321b7a063406120a275b16576848174619297827182b0628742714280426042928140514321b0215021) = box29715_12_gram14_run96 :=
  run_from_eq row29715Orientation.signs 32 87 0x2096908696b5967386739573907380739763769263927382708280b1b891978192813281b8219521532183709730632073ba32ba83b9b39752b6a275b365b265b1657584817463926192738271827082b0629062913280b1b891b7819781b2819281b82185215321b7a0634097ba73ba639752b68396b265b16581747653619271827082b062913280b1b891b291b7819781928140515021b7a097ba73ba52b6a975b365b265b16575848174619271827082a952913280b1b891b291b7819281952185215321b7a063406120a275b16576848174619297827182b0628742714280426042928140514321b0215021 box29715_12_gram14_run0_eq (run_from_eq row29715Orientation.signs 32 55 0x2096908696b5967386739573907380739763769263927382708280b1b891978192813281b8219521532183709730632073ba32ba83b9b39752b6a275b365b265b1657584817463926192738271827082b0629062913280b1b891b7819781b2819281b82185215321b7a0634097ba73ba639752b68396b265b16581747653619271827082b062913280b1b891b291b7819781928140515021b7a097ba73ba52b6a975b365b265b165758481746192 box29715_12_gram14_run32_eq (run_from_eq row29715Orientation.signs 32 23 0x2096908696b5967386739573907380739763769263927382708280b1b891978192813281b8219521532183709730632073ba32ba83b9b39752b6a275b365b265b1657584817463926192738271827082b0629062913280b1b891b7819781b2819281b82185215321b7a0634097ba box29715_12_gram14_run64_eq (box29715_12_gram14_run96_eq)))

def box29715_12_gram14 : Tree 12 := .close 119 0x2096908696b5967386739573907380739763769263927382708280b1b891978192813281b8219521532183709730632073ba32ba83b9b39752b6a275b365b265b1657584817463926192738271827082b0629062913280b1b891b7819781b2819281b82185215321b7a0634097ba73ba639752b68396b265b16581747653619271827082b062913280b1b891b291b7819781928140515021b7a097ba73ba52b6a975b365b265b16575848174619271827082a952913280b1b891b291b7819281952185215321b7a063406120a275b16576848174619297827182b0628742714280426042928140514321b0215021
private theorem box29715_12_gram14_checked : box29715_12_gram14.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box29715_12_gram14_run (by decide +kernel)

private def box29715_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram13_right.bind (run row29715Orientation.signs 6 0x514252b6b265b2815241b821))).map Grid.toRows)
private def box29715_12_gram15_run0 : Option (Grid 12) := box29715_12_gram15_run0Rows.map Grid.ofRows
private theorem box29715_12_gram15_run0_eq : (box29715_12_gram13_right.bind (run row29715Orientation.signs 6 0x514252b6b265b2815241b821)) = box29715_12_gram15_run0 := by decide +kernel

private theorem box29715_12_gram15_run : box29715_12_gram13_right.bind (run row29715Orientation.signs 6 0x514252b6b265b2815241b821) = box29715_12_gram15_run0 :=
  box29715_12_gram15_run0_eq

def box29715_12_gram15 : Tree 12 := .close 6 0x514252b6b265b2815241b821
private theorem box29715_12_gram15_checked : box29715_12_gram15.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box29715_12_gram15_run (by decide +kernel)

def box29715_12_gram13 : Tree 12 := .split 58 0x52b6b26581747182b891b28152b6b265b1658174619271829132b891b281928152b6b265b1658174619271829132b891b281928152b6b1658174619271829132b891b28192819132b8919281b16581746192718291329281b78481749132b8917182438192818321b26581747142524161203210 2 4 (-129596770932299) box29715_12_gram14 box29715_12_gram15
private theorem box29715_12_gram13_checked : box29715_12_gram13.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box29715_12_gram13_run box29715_12_gram13_left_eq box29715_12_gram13_right_eq box29715_12_gram14_checked box29715_12_gram15_checked

private def box29715_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram12_right.bind (run row29715Orientation.signs 20 0xa7537541734153214321321073a575842174715475a3738271828521832153218174714252413210))).map Grid.toRows)
private def box29715_12_gram16_run0 : Option (Grid 12) := box29715_12_gram16_run0Rows.map Grid.ofRows
private theorem box29715_12_gram16_run0_eq : (box29715_12_gram12_right.bind (run row29715Orientation.signs 20 0xa7537541734153214321321073a575842174715475a3738271828521832153218174714252413210)) = box29715_12_gram16_run0 := by decide +kernel

private theorem box29715_12_gram16_run : box29715_12_gram12_right.bind (run row29715Orientation.signs 20 0xa7537541734153214321321073a575842174715475a3738271828521832153218174714252413210) = box29715_12_gram16_run0 :=
  box29715_12_gram16_run0_eq

def box29715_12_gram16 : Tree 12 := .close 20 0xa7537541734153214321321073a575842174715475a3738271828521832153218174714252413210
private theorem box29715_12_gram16_checked : box29715_12_gram16.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box29715_12_gram16_run (by decide +kernel)

def box29715_12_gram12 : Tree 12 := .split 2 0x71828742 1 2 (41491349540155) box29715_12_gram13 box29715_12_gram16
private theorem box29715_12_gram12_checked : box29715_12_gram12.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box29715_12_gram12_run box29715_12_gram12_left_eq box29715_12_gram12_right_eq box29715_12_gram13_checked box29715_12_gram16_checked

private def box29715_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram11_right.bind (run row29715Orientation.signs 30 0x52b6b265b28152b6b265817461927182b891b281928152b6b26581747182b891b28181747182b8918174718281747182817471828742814260425241))).map Grid.toRows)
private def box29715_12_gram17_run0 : Option (Grid 12) := box29715_12_gram17_run0Rows.map Grid.ofRows
private theorem box29715_12_gram17_run0_eq : (box29715_12_gram11_right.bind (run row29715Orientation.signs 30 0x52b6b265b28152b6b265817461927182b891b281928152b6b26581747182b891b28181747182b8918174718281747182817471828742814260425241)) = box29715_12_gram17_run0 := by decide +kernel

private theorem box29715_12_gram17_run : box29715_12_gram11_right.bind (run row29715Orientation.signs 30 0x52b6b265b28152b6b265817461927182b891b281928152b6b26581747182b891b28181747182b8918174718281747182817471828742814260425241) = box29715_12_gram17_run0 :=
  box29715_12_gram17_run0_eq

private def box29715_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram17_run0 0 0 1 2 (41491349540155) false).map Grid.toRows)
private def box29715_12_gram17_left : Option (Grid 12) := box29715_12_gram17_leftRows.map Grid.ofRows
private theorem box29715_12_gram17_left_eq : splitChild? row29715Orientation.signs box29715_12_gram17_run0 0 0 1 2 (41491349540155) false = box29715_12_gram17_left := by decide +kernel

private def box29715_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram17_run0 0 0 1 2 (41491349540155) true).map Grid.toRows)
private def box29715_12_gram17_right : Option (Grid 12) := box29715_12_gram17_rightRows.map Grid.ofRows
private theorem box29715_12_gram17_right_eq : splitChild? row29715Orientation.signs box29715_12_gram17_run0 0 0 1 2 (41491349540155) true = box29715_12_gram17_right := by decide +kernel

private def box29715_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram17_left.bind (run row29715Orientation.signs 9 0x21b9b265b165619261529132928152413210))).map Grid.toRows)
private def box29715_12_gram18_run0 : Option (Grid 12) := box29715_12_gram18_run0Rows.map Grid.ofRows
private theorem box29715_12_gram18_run0_eq : (box29715_12_gram17_left.bind (run row29715Orientation.signs 9 0x21b9b265b165619261529132928152413210)) = box29715_12_gram18_run0 := by decide +kernel

private theorem box29715_12_gram18_run : box29715_12_gram17_left.bind (run row29715Orientation.signs 9 0x21b9b265b165619261529132928152413210) = box29715_12_gram18_run0 :=
  box29715_12_gram18_run0_eq

def box29715_12_gram18 : Tree 12 := .close 9 0x21b9b265b165619261529132928152413210
private theorem box29715_12_gram18_checked : box29715_12_gram18.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box29715_12_gram18_run (by decide +kernel)

private def box29715_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram17_right.bind (run row29715Orientation.signs 25 0x52b6b2655263639292b1b291928153216340639852b6b265b16581746192718261529132b281928152418321632143213210))).map Grid.toRows)
private def box29715_12_gram19_run0 : Option (Grid 12) := box29715_12_gram19_run0Rows.map Grid.ofRows
private theorem box29715_12_gram19_run0_eq : (box29715_12_gram17_right.bind (run row29715Orientation.signs 25 0x52b6b2655263639292b1b291928153216340639852b6b265b16581746192718261529132b281928152418321632143213210)) = box29715_12_gram19_run0 := by decide +kernel

private theorem box29715_12_gram19_run : box29715_12_gram17_right.bind (run row29715Orientation.signs 25 0x52b6b2655263639292b1b291928153216340639852b6b265b16581746192718261529132b281928152418321632143213210) = box29715_12_gram19_run0 :=
  box29715_12_gram19_run0_eq

def box29715_12_gram19 : Tree 12 := .close 25 0x52b6b2655263639292b1b291928153216340639852b6b265b16581746192718261529132b281928152418321632143213210
private theorem box29715_12_gram19_checked : box29715_12_gram19.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box29715_12_gram19_run (by decide +kernel)

def box29715_12_gram17 : Tree 12 := .split 30 0x52b6b265b28152b6b265817461927182b891b281928152b6b26581747182b891b28181747182b8918174718281747182817471828742814260425241 1 2 (41491349540155) box29715_12_gram18 box29715_12_gram19
private theorem box29715_12_gram17_checked : box29715_12_gram17.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box29715_12_gram17_run box29715_12_gram17_left_eq box29715_12_gram17_right_eq box29715_12_gram18_checked box29715_12_gram19_checked

def box29715_12_gram11 : Tree 12 := .split 0 0x0 2 4 (-122441325630904) box29715_12_gram12 box29715_12_gram17
private theorem box29715_12_gram11_checked : box29715_12_gram11.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box29715_12_gram11_run box29715_12_gram11_left_eq box29715_12_gram11_right_eq box29715_12_gram12_checked box29715_12_gram17_checked

private def box29715_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram10_right.bind (run row29715Orientation.signs 5 0x73a55321524183213210))).map Grid.toRows)
private def box29715_12_gram20_run0 : Option (Grid 12) := box29715_12_gram20_run0Rows.map Grid.ofRows
private theorem box29715_12_gram20_run0_eq : (box29715_12_gram10_right.bind (run row29715Orientation.signs 5 0x73a55321524183213210)) = box29715_12_gram20_run0 := by decide +kernel

private theorem box29715_12_gram20_run : box29715_12_gram10_right.bind (run row29715Orientation.signs 5 0x73a55321524183213210) = box29715_12_gram20_run0 :=
  box29715_12_gram20_run0_eq

private def box29715_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram20_run0 0 0 2 4 (-122441325630904) false).map Grid.toRows)
private def box29715_12_gram20_left : Option (Grid 12) := box29715_12_gram20_leftRows.map Grid.ofRows
private theorem box29715_12_gram20_left_eq : splitChild? row29715Orientation.signs box29715_12_gram20_run0 0 0 2 4 (-122441325630904) false = box29715_12_gram20_left := by decide +kernel

private def box29715_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram20_run0 0 0 2 4 (-122441325630904) true).map Grid.toRows)
private def box29715_12_gram20_right : Option (Grid 12) := box29715_12_gram20_rightRows.map Grid.ofRows
private theorem box29715_12_gram20_right_eq : splitChild? row29715Orientation.signs box29715_12_gram20_run0 0 0 2 4 (-122441325630904) true = box29715_12_gram20_right := by decide +kernel

private def box29715_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram20_left.bind (run row29715Orientation.signs 8 0x5374735475a373824382837287424321))).map Grid.toRows)
private def box29715_12_gram21_run0 : Option (Grid 12) := box29715_12_gram21_run0Rows.map Grid.ofRows
private theorem box29715_12_gram21_run0_eq : (box29715_12_gram20_left.bind (run row29715Orientation.signs 8 0x5374735475a373824382837287424321)) = box29715_12_gram21_run0 := by decide +kernel

private theorem box29715_12_gram21_run : box29715_12_gram20_left.bind (run row29715Orientation.signs 8 0x5374735475a373824382837287424321) = box29715_12_gram21_run0 :=
  box29715_12_gram21_run0_eq

def box29715_12_gram21 : Tree 12 := .close 8 0x5374735475a373824382837287424321
private theorem box29715_12_gram21_checked : box29715_12_gram21.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box29715_12_gram21_run (by decide +kernel)

private def box29715_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram20_right.bind (run row29715Orientation.signs 32 0x715475a37382832153213210217471547541713073a5708275418021713073a581747541713075a37382718270828321802181747130708280327382837287428042))).map Grid.toRows)
private def box29715_12_gram22_run0 : Option (Grid 12) := box29715_12_gram22_run0Rows.map Grid.ofRows
private theorem box29715_12_gram22_run0_eq : (box29715_12_gram20_right.bind (run row29715Orientation.signs 32 0x715475a37382832153213210217471547541713073a5708275418021713073a581747541713075a37382718270828321802181747130708280327382837287428042)) = box29715_12_gram22_run0 := by decide +kernel

private def box29715_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram22_run0.bind (run row29715Orientation.signs 1 0x7154))).map Grid.toRows)
private def box29715_12_gram22_run32 : Option (Grid 12) := box29715_12_gram22_run32Rows.map Grid.ofRows
private theorem box29715_12_gram22_run32_eq : (box29715_12_gram22_run0.bind (run row29715Orientation.signs 1 0x7154)) = box29715_12_gram22_run32 := by decide +kernel

private theorem box29715_12_gram22_run : box29715_12_gram20_right.bind (run row29715Orientation.signs 33 0x715475a37382832153213210217471547541713073a5708275418021713073a581747541713075a37382718270828321802181747130708280327382837287428042) = box29715_12_gram22_run32 :=
  run_from_eq row29715Orientation.signs 32 1 0x715475a37382832153213210217471547541713073a5708275418021713073a581747541713075a37382718270828321802181747130708280327382837287428042 box29715_12_gram22_run0_eq (box29715_12_gram22_run32_eq)

def box29715_12_gram22 : Tree 12 := .close 33 0x715475a37382832153213210217471547541713073a5708275418021713073a581747541713075a37382718270828321802181747130708280327382837287428042
private theorem box29715_12_gram22_checked : box29715_12_gram22.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box29715_12_gram22_run (by decide +kernel)

def box29715_12_gram20 : Tree 12 := .split 5 0x73a55321524183213210 2 4 (-122441325630904) box29715_12_gram21 box29715_12_gram22
private theorem box29715_12_gram20_checked : box29715_12_gram20.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box29715_12_gram20_run box29715_12_gram20_left_eq box29715_12_gram20_right_eq box29715_12_gram21_checked box29715_12_gram22_checked

def box29715_12_gram10 : Tree 12 := .split 0 0x0 1 2 (55300406977983) box29715_12_gram11 box29715_12_gram20
private theorem box29715_12_gram10_checked : box29715_12_gram10.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box29715_12_gram10_run box29715_12_gram10_left_eq box29715_12_gram10_right_eq box29715_12_gram11_checked box29715_12_gram20_checked

def box29715_12_gram2 : Tree 12 := .split 1 0x4251 2 4 (-136752216233693) box29715_12_gram3 box29715_12_gram10
private theorem box29715_12_gram2_checked : box29715_12_gram2.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box29715_12_gram2_run box29715_12_gram2_left_eq box29715_12_gram2_right_eq box29715_12_gram3_checked box29715_12_gram10_checked

private def box29715_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram1_right.bind (run row29715Orientation.signs 16 0x8472873283212130321073a57584874285324251534152418321432121303210))).map Grid.toRows)
private def box29715_12_gram23_run0 : Option (Grid 12) := box29715_12_gram23_run0Rows.map Grid.ofRows
private theorem box29715_12_gram23_run0_eq : (box29715_12_gram1_right.bind (run row29715Orientation.signs 16 0x8472873283212130321073a57584874285324251534152418321432121303210)) = box29715_12_gram23_run0 := by decide +kernel

private theorem box29715_12_gram23_run : box29715_12_gram1_right.bind (run row29715Orientation.signs 16 0x8472873283212130321073a57584874285324251534152418321432121303210) = box29715_12_gram23_run0 :=
  box29715_12_gram23_run0_eq

def box29715_12_gram23 : Tree 12 := .close 16 0x8472873283212130321073a57584874285324251534152418321432121303210
private theorem box29715_12_gram23_checked : box29715_12_gram23.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box29715_12_gram23_run (by decide +kernel)

def box29715_12_gram1 : Tree 12 := .split 1 0x2140 1 2 (82918521853639) box29715_12_gram2 box29715_12_gram23
theorem box29715_12_gram1_checked : box29715_12_gram1.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box29715_12_gram1_run box29715_12_gram1_left_eq box29715_12_gram1_right_eq box29715_12_gram2_checked box29715_12_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
