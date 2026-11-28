module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds

/-! # Gram checks for row 19941 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_11_gram68_run : box19941_11_gram16_right.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram16_right :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram16_right

private def box19941_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram16_right 0 0 3 11 (-136074157382388) false).map Grid.toRows)
private def box19941_11_gram68_left : Option (Grid 12) := box19941_11_gram68_leftRows.map Grid.ofRows
private theorem box19941_11_gram68_left_eq : splitChild? row19941Orientation.signs box19941_11_gram16_right 0 0 3 11 (-136074157382388) false = box19941_11_gram68_left := by decide +kernel

private def box19941_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram16_right 0 0 3 11 (-136074157382388) true).map Grid.toRows)
private def box19941_11_gram68_right : Option (Grid 12) := box19941_11_gram68_rightRows.map Grid.ofRows
private theorem box19941_11_gram68_right_eq : splitChild? row19941Orientation.signs box19941_11_gram16_right 0 0 3 11 (-136074157382388) true = box19941_11_gram68_right := by decide +kernel

private def box19941_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram68_left.bind (run row19941Orientation.signs 10 0xb47174bab7a474b1b74174bab74174ba74b1b731))).map Grid.toRows)
private def box19941_11_gram69_run0 : Option (Grid 12) := box19941_11_gram69_run0Rows.map Grid.ofRows
private theorem box19941_11_gram69_run0_eq : (box19941_11_gram68_left.bind (run row19941Orientation.signs 10 0xb47174bab7a474b1b74174bab74174ba74b1b731)) = box19941_11_gram69_run0 := by decide +kernel

private theorem box19941_11_gram69_run : box19941_11_gram68_left.bind (run row19941Orientation.signs 10 0xb47174bab7a474b1b74174bab74174ba74b1b731) = box19941_11_gram69_run0 :=
  box19941_11_gram69_run0_eq

def box19941_11_gram69 : Tree 12 := .close 10 0xb47174bab7a474b1b74174bab74174ba74b1b731
private theorem box19941_11_gram69_checked : box19941_11_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram68_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram69_run (by decide +kernel)

private theorem box19941_11_gram70_run : box19941_11_gram68_right.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram68_right :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram68_right

private def box19941_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram68_right 0 0 4 11 (89453929917238) false).map Grid.toRows)
private def box19941_11_gram70_left : Option (Grid 12) := box19941_11_gram70_leftRows.map Grid.ofRows
private theorem box19941_11_gram70_left_eq : splitChild? row19941Orientation.signs box19941_11_gram68_right 0 0 4 11 (89453929917238) false = box19941_11_gram70_left := by decide +kernel

private def box19941_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram68_right 0 0 4 11 (89453929917238) true).map Grid.toRows)
private def box19941_11_gram70_right : Option (Grid 12) := box19941_11_gram70_rightRows.map Grid.ofRows
private theorem box19941_11_gram70_right_eq : splitChild? row19941Orientation.signs box19941_11_gram68_right 0 0 4 11 (89453929917238) true = box19941_11_gram70_right := by decide +kernel

private theorem box19941_11_gram71_run : box19941_11_gram70_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram70_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram70_left

private def box19941_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram70_left 0 0 1 11 (42833702452090) false).map Grid.toRows)
private def box19941_11_gram71_left : Option (Grid 12) := box19941_11_gram71_leftRows.map Grid.ofRows
private theorem box19941_11_gram71_left_eq : splitChild? row19941Orientation.signs box19941_11_gram70_left 0 0 1 11 (42833702452090) false = box19941_11_gram71_left := by decide +kernel

private def box19941_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram70_left 0 0 1 11 (42833702452090) true).map Grid.toRows)
private def box19941_11_gram71_right : Option (Grid 12) := box19941_11_gram71_rightRows.map Grid.ofRows
private theorem box19941_11_gram71_right_eq : splitChild? row19941Orientation.signs box19941_11_gram70_left 0 0 1 11 (42833702452090) true = box19941_11_gram71_right := by decide +kernel

private def box19941_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram71_left.bind (run row19941Orientation.signs 16 0xb052653270b1657143b771b3b073a5b174b170b1b7a1a1b4b251b051b731b031))).map Grid.toRows)
private def box19941_11_gram72_run0 : Option (Grid 12) := box19941_11_gram72_run0Rows.map Grid.ofRows
private theorem box19941_11_gram72_run0_eq : (box19941_11_gram71_left.bind (run row19941Orientation.signs 16 0xb052653270b1657143b771b3b073a5b174b170b1b7a1a1b4b251b051b731b031)) = box19941_11_gram72_run0 := by decide +kernel

private theorem box19941_11_gram72_run : box19941_11_gram71_left.bind (run row19941Orientation.signs 16 0xb052653270b1657143b771b3b073a5b174b170b1b7a1a1b4b251b051b731b031) = box19941_11_gram72_run0 :=
  box19941_11_gram72_run0_eq

private def box19941_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram72_run0 0 0 3 11 (-124419100516101) false).map Grid.toRows)
private def box19941_11_gram72_left : Option (Grid 12) := box19941_11_gram72_leftRows.map Grid.ofRows
private theorem box19941_11_gram72_left_eq : splitChild? row19941Orientation.signs box19941_11_gram72_run0 0 0 3 11 (-124419100516101) false = box19941_11_gram72_left := by decide +kernel

private def box19941_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram72_run0 0 0 3 11 (-124419100516101) true).map Grid.toRows)
private def box19941_11_gram72_right : Option (Grid 12) := box19941_11_gram72_rightRows.map Grid.ofRows
private theorem box19941_11_gram72_right_eq : splitChild? row19941Orientation.signs box19941_11_gram72_run0 0 0 3 11 (-124419100516101) true = box19941_11_gram72_right := by decide +kernel

private def box19941_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram72_left.bind (run row19941Orientation.signs 32 0x548784967586857686758765869487b384b36532643243b142b1b7a16340b240324075ba74ba649885b78496427686756375a1b4869487b384b3b1736453604360526532a5b174b154b143b172b142b140b1b7a15071b73175ba649885b784b754b7a1b786756375a1b484b371b3b173b0526532a5b174b143b1b7a1b731b21075ba74ba85b7a1b76375a1b487b3b173b0736532a5b1b7a1b73175baa1b76375a1b471b3b1736532a5b1b7a1b731703175baa1b76375a1b471b3b173b7a1a57175ba71b3b731b031))).map Grid.toRows)
private def box19941_11_gram73_run0 : Option (Grid 12) := box19941_11_gram73_run0Rows.map Grid.ofRows
private theorem box19941_11_gram73_run0_eq : (box19941_11_gram72_left.bind (run row19941Orientation.signs 32 0x548784967586857686758765869487b384b36532643243b142b1b7a16340b240324075ba74ba649885b78496427686756375a1b4869487b384b3b1736453604360526532a5b174b154b143b172b142b140b1b7a15071b73175ba649885b784b754b7a1b786756375a1b484b371b3b173b0526532a5b174b143b1b7a1b731b21075ba74ba85b7a1b76375a1b487b3b173b0736532a5b1b7a1b73175baa1b76375a1b471b3b1736532a5b1b7a1b731703175baa1b76375a1b471b3b173b7a1a57175ba71b3b731b031)) = box19941_11_gram73_run0 := by decide +kernel

private def box19941_11_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram73_run0.bind (run row19941Orientation.signs 32 0x548784967586857686758765869487b384b36532643243b142b1b7a16340b240324075ba74ba649885b78496427686756375a1b4869487b384b3b1736453604360526532a5b174b154b143b172b142b140b1b7a15071b73175ba649885b784b754b7a1b786756375a1b484b371b3b173b0526532a5b174b143b1b7a1b731b21075ba74ba85b7a1b7))).map Grid.toRows)
private def box19941_11_gram73_run32 : Option (Grid 12) := box19941_11_gram73_run32Rows.map Grid.ofRows
private theorem box19941_11_gram73_run32_eq : (box19941_11_gram73_run0.bind (run row19941Orientation.signs 32 0x548784967586857686758765869487b384b36532643243b142b1b7a16340b240324075ba74ba649885b78496427686756375a1b4869487b384b3b1736453604360526532a5b174b154b143b172b142b140b1b7a15071b73175ba649885b784b754b7a1b786756375a1b484b371b3b173b0526532a5b174b143b1b7a1b731b21075ba74ba85b7a1b7)) = box19941_11_gram73_run32 := by decide +kernel

private def box19941_11_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram73_run32.bind (run row19941Orientation.signs 32 0x548784967586857686758765869487b384b36532643243b142b1b7a16340b240324075ba74ba649885b78496427686756375a1b4869487b384b3b1736453604360526532a5b174b1))).map Grid.toRows)
private def box19941_11_gram73_run64 : Option (Grid 12) := box19941_11_gram73_run64Rows.map Grid.ofRows
private theorem box19941_11_gram73_run64_eq : (box19941_11_gram73_run32.bind (run row19941Orientation.signs 32 0x548784967586857686758765869487b384b36532643243b142b1b7a16340b240324075ba74ba649885b78496427686756375a1b4869487b384b3b1736453604360526532a5b174b1)) = box19941_11_gram73_run64 := by decide +kernel

private def box19941_11_gram73_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram73_run64.bind (run row19941Orientation.signs 4 0x5487849675868576))).map Grid.toRows)
private def box19941_11_gram73_run96 : Option (Grid 12) := box19941_11_gram73_run96Rows.map Grid.ofRows
private theorem box19941_11_gram73_run96_eq : (box19941_11_gram73_run64.bind (run row19941Orientation.signs 4 0x5487849675868576)) = box19941_11_gram73_run96 := by decide +kernel

private theorem box19941_11_gram73_run : box19941_11_gram72_left.bind (run row19941Orientation.signs 100 0x548784967586857686758765869487b384b36532643243b142b1b7a16340b240324075ba74ba649885b78496427686756375a1b4869487b384b3b1736453604360526532a5b174b154b143b172b142b140b1b7a15071b73175ba649885b784b754b7a1b786756375a1b484b371b3b173b0526532a5b174b143b1b7a1b731b21075ba74ba85b7a1b76375a1b487b3b173b0736532a5b1b7a1b73175baa1b76375a1b471b3b1736532a5b1b7a1b731703175baa1b76375a1b471b3b173b7a1a57175ba71b3b731b031) = box19941_11_gram73_run96 :=
  run_from_eq row19941Orientation.signs 32 68 0x548784967586857686758765869487b384b36532643243b142b1b7a16340b240324075ba74ba649885b78496427686756375a1b4869487b384b3b1736453604360526532a5b174b154b143b172b142b140b1b7a15071b73175ba649885b784b754b7a1b786756375a1b484b371b3b173b0526532a5b174b143b1b7a1b731b21075ba74ba85b7a1b76375a1b487b3b173b0736532a5b1b7a1b73175baa1b76375a1b471b3b1736532a5b1b7a1b731703175baa1b76375a1b471b3b173b7a1a57175ba71b3b731b031 box19941_11_gram73_run0_eq (run_from_eq row19941Orientation.signs 32 36 0x548784967586857686758765869487b384b36532643243b142b1b7a16340b240324075ba74ba649885b78496427686756375a1b4869487b384b3b1736453604360526532a5b174b154b143b172b142b140b1b7a15071b73175ba649885b784b754b7a1b786756375a1b484b371b3b173b0526532a5b174b143b1b7a1b731b21075ba74ba85b7a1b7 box19941_11_gram73_run32_eq (run_from_eq row19941Orientation.signs 32 4 0x548784967586857686758765869487b384b36532643243b142b1b7a16340b240324075ba74ba649885b78496427686756375a1b4869487b384b3b1736453604360526532a5b174b1 box19941_11_gram73_run64_eq (box19941_11_gram73_run96_eq)))

def box19941_11_gram73 : Tree 12 := .close 100 0x548784967586857686758765869487b384b36532643243b142b1b7a16340b240324075ba74ba649885b78496427686756375a1b4869487b384b3b1736453604360526532a5b174b154b143b172b142b140b1b7a15071b73175ba649885b784b754b7a1b786756375a1b484b371b3b173b0526532a5b174b143b1b7a1b731b21075ba74ba85b7a1b76375a1b487b3b173b0736532a5b1b7a1b73175baa1b76375a1b471b3b1736532a5b1b7a1b731703175baa1b76375a1b471b3b173b7a1a57175ba71b3b731b031
private theorem box19941_11_gram73_checked : box19941_11_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram72_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram73_run (by decide +kernel)

private def box19941_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram72_right.bind (run row19941Orientation.signs 9 0xb05221b0b073b253b05270b1b21071b3b073))).map Grid.toRows)
private def box19941_11_gram74_run0 : Option (Grid 12) := box19941_11_gram74_run0Rows.map Grid.ofRows
private theorem box19941_11_gram74_run0_eq : (box19941_11_gram72_right.bind (run row19941Orientation.signs 9 0xb05221b0b073b253b05270b1b21071b3b073)) = box19941_11_gram74_run0 := by decide +kernel

private theorem box19941_11_gram74_run : box19941_11_gram72_right.bind (run row19941Orientation.signs 9 0xb05221b0b073b253b05270b1b21071b3b073) = box19941_11_gram74_run0 :=
  box19941_11_gram74_run0_eq

private def box19941_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram74_run0 0 0 1 11 (31178645585803) false).map Grid.toRows)
private def box19941_11_gram74_left : Option (Grid 12) := box19941_11_gram74_leftRows.map Grid.ofRows
private theorem box19941_11_gram74_left_eq : splitChild? row19941Orientation.signs box19941_11_gram74_run0 0 0 1 11 (31178645585803) false = box19941_11_gram74_left := by decide +kernel

private def box19941_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram74_run0 0 0 1 11 (31178645585803) true).map Grid.toRows)
private def box19941_11_gram74_right : Option (Grid 12) := box19941_11_gram74_rightRows.map Grid.ofRows
private theorem box19941_11_gram74_right_eq : splitChild? row19941Orientation.signs box19941_11_gram74_run0 0 0 1 11 (31178645585803) true = box19941_11_gram74_right := by decide +kernel

private def box19941_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram74_left.bind (run row19941Orientation.signs 12 0x52b3b253536232102153532121b032102153b03121b03210))).map Grid.toRows)
private def box19941_11_gram75_run0 : Option (Grid 12) := box19941_11_gram75_run0Rows.map Grid.ofRows
private theorem box19941_11_gram75_run0_eq : (box19941_11_gram74_left.bind (run row19941Orientation.signs 12 0x52b3b253536232102153532121b032102153b03121b03210)) = box19941_11_gram75_run0 := by decide +kernel

private theorem box19941_11_gram75_run : box19941_11_gram74_left.bind (run row19941Orientation.signs 12 0x52b3b253536232102153532121b032102153b03121b03210) = box19941_11_gram75_run0 :=
  box19941_11_gram75_run0_eq

def box19941_11_gram75 : Tree 12 := .close 12 0x52b3b253536232102153532121b032102153b03121b03210
private theorem box19941_11_gram75_checked : box19941_11_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram74_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram75_run (by decide +kernel)

private def box19941_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram74_right.bind (run row19941Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box19941_11_gram76_run0 : Option (Grid 12) := box19941_11_gram76_run0Rows.map Grid.ofRows
private theorem box19941_11_gram76_run0_eq : (box19941_11_gram74_right.bind (run row19941Orientation.signs 2 0x10b3b051)) = box19941_11_gram76_run0 := by decide +kernel

private theorem box19941_11_gram76_run : box19941_11_gram74_right.bind (run row19941Orientation.signs 2 0x10b3b051) = box19941_11_gram76_run0 :=
  box19941_11_gram76_run0_eq

def box19941_11_gram76 : Tree 12 := .close 2 0x10b3b051
private theorem box19941_11_gram76_checked : box19941_11_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram74_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram76_run (by decide +kernel)

def box19941_11_gram74 : Tree 12 := .split 9 0xb05221b0b073b253b05270b1b21071b3b073 1 11 (31178645585803) box19941_11_gram75 box19941_11_gram76
private theorem box19941_11_gram74_checked : box19941_11_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram72_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram74_run box19941_11_gram74_left_eq box19941_11_gram74_right_eq box19941_11_gram75_checked box19941_11_gram76_checked

def box19941_11_gram72 : Tree 12 := .split 16 0xb052653270b1657143b771b3b073a5b174b170b1b7a1a1b4b251b051b731b031 3 11 (-124419100516101) box19941_11_gram73 box19941_11_gram74
private theorem box19941_11_gram72_checked : box19941_11_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram71_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram72_run box19941_11_gram72_left_eq box19941_11_gram72_right_eq box19941_11_gram73_checked box19941_11_gram74_checked

private def box19941_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram71_right.bind (run row19941Orientation.signs 18 0x10b5b17575b450b475a4b07374b1b7a1703170b4b7a474b174ba71baa1b454b1b051b731))).map Grid.toRows)
private def box19941_11_gram77_run0 : Option (Grid 12) := box19941_11_gram77_run0Rows.map Grid.ofRows
private theorem box19941_11_gram77_run0_eq : (box19941_11_gram71_right.bind (run row19941Orientation.signs 18 0x10b5b17575b450b475a4b07374b1b7a1703170b4b7a474b174ba71baa1b454b1b051b731)) = box19941_11_gram77_run0 := by decide +kernel

private theorem box19941_11_gram77_run : box19941_11_gram71_right.bind (run row19941Orientation.signs 18 0x10b5b17575b450b475a4b07374b1b7a1703170b4b7a474b174ba71baa1b454b1b051b731) = box19941_11_gram77_run0 :=
  box19941_11_gram77_run0_eq

def box19941_11_gram77 : Tree 12 := .close 18 0x10b5b17575b450b475a4b07374b1b7a1703170b4b7a474b174ba71baa1b454b1b051b731
private theorem box19941_11_gram77_checked : box19941_11_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram71_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram77_run (by decide +kernel)

def box19941_11_gram71 : Tree 12 := .split 0 0x0 1 11 (42833702452090) box19941_11_gram72 box19941_11_gram77
private theorem box19941_11_gram71_checked : box19941_11_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram70_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram71_run box19941_11_gram71_left_eq box19941_11_gram71_right_eq box19941_11_gram72_checked box19941_11_gram77_checked

private def box19941_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram70_right.bind (run row19941Orientation.signs 14 0x74ba6571b271b73143b7a1b471b3b17374b1b7a1b7a474baa1b474b1))).map Grid.toRows)
private def box19941_11_gram78_run0 : Option (Grid 12) := box19941_11_gram78_run0Rows.map Grid.ofRows
private theorem box19941_11_gram78_run0_eq : (box19941_11_gram70_right.bind (run row19941Orientation.signs 14 0x74ba6571b271b73143b7a1b471b3b17374b1b7a1b7a474baa1b474b1)) = box19941_11_gram78_run0 := by decide +kernel

private theorem box19941_11_gram78_run : box19941_11_gram70_right.bind (run row19941Orientation.signs 14 0x74ba6571b271b73143b7a1b471b3b17374b1b7a1b7a474baa1b474b1) = box19941_11_gram78_run0 :=
  box19941_11_gram78_run0_eq

private def box19941_11_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram78_run0 0 0 1 11 (33760232073704) false).map Grid.toRows)
private def box19941_11_gram78_left : Option (Grid 12) := box19941_11_gram78_leftRows.map Grid.ofRows
private theorem box19941_11_gram78_left_eq : splitChild? row19941Orientation.signs box19941_11_gram78_run0 0 0 1 11 (33760232073704) false = box19941_11_gram78_left := by decide +kernel

private def box19941_11_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram78_run0 0 0 1 11 (33760232073704) true).map Grid.toRows)
private def box19941_11_gram78_right : Option (Grid 12) := box19941_11_gram78_rightRows.map Grid.ofRows
private theorem box19941_11_gram78_right_eq : splitChild? row19941Orientation.signs box19941_11_gram78_run0 0 0 1 11 (33760232073704) true = box19941_11_gram78_right := by decide +kernel

private def box19941_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram78_left.bind (run row19941Orientation.signs 32 0x6498427686756375869472532153b0526052653272b150413240643021306498427686756375869472536052653272b140b15041324064302130b21064984276867563758694b073725321536052653272b170b140b1504132406430213064984276867563758694b0737253b0526052653270b140b1504132406430b21064984276867563758694b07384534253b052653272b170b140b16430b21085b76375b073b052605265325041b21075ba84b7637587b3653274b170b140b1b7a1637571b3b073b052653270b1b7a1a571b21075ba637571b3b073b052653270b1b7a1a571b21075ba71b3b073a5b170b1b7a174baa1b471b3b05254b143b1b7a1b731))).map Grid.toRows)
private def box19941_11_gram79_run0 : Option (Grid 12) := box19941_11_gram79_run0Rows.map Grid.ofRows
private theorem box19941_11_gram79_run0_eq : (box19941_11_gram78_left.bind (run row19941Orientation.signs 32 0x6498427686756375869472532153b0526052653272b150413240643021306498427686756375869472536052653272b140b15041324064302130b21064984276867563758694b073725321536052653272b170b140b1504132406430213064984276867563758694b0737253b0526052653270b140b1504132406430b21064984276867563758694b07384534253b052653272b170b140b16430b21085b76375b073b052605265325041b21075ba84b7637587b3653274b170b140b1b7a1637571b3b073b052653270b1b7a1a571b21075ba637571b3b073b052653270b1b7a1a571b21075ba71b3b073a5b170b1b7a174baa1b471b3b05254b143b1b7a1b731)) = box19941_11_gram79_run0 := by decide +kernel

private def box19941_11_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram79_run0.bind (run row19941Orientation.signs 32 0x6498427686756375869472532153b0526052653272b150413240643021306498427686756375869472536052653272b140b15041324064302130b21064984276867563758694b073725321536052653272b170b140b1504132406430213064984276867563758694b0737253b0526052653270b140b1504132406430b21064984276867563758694b07384534253b052653272b170b140b16430b21085b76375b073b052605265325041b21075ba84b7637587b3653274b170b140b1b7a16375))).map Grid.toRows)
private def box19941_11_gram79_run32 : Option (Grid 12) := box19941_11_gram79_run32Rows.map Grid.ofRows
private theorem box19941_11_gram79_run32_eq : (box19941_11_gram79_run0.bind (run row19941Orientation.signs 32 0x6498427686756375869472532153b0526052653272b150413240643021306498427686756375869472536052653272b140b15041324064302130b21064984276867563758694b073725321536052653272b170b140b1504132406430213064984276867563758694b0737253b0526052653270b140b1504132406430b21064984276867563758694b07384534253b052653272b170b140b16430b21085b76375b073b052605265325041b21075ba84b7637587b3653274b170b140b1b7a16375)) = box19941_11_gram79_run32 := by decide +kernel

private def box19941_11_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram79_run32.bind (run row19941Orientation.signs 32 0x6498427686756375869472532153b0526052653272b150413240643021306498427686756375869472536052653272b140b15041324064302130b21064984276867563758694b073725321536052653272b170b140b1504132406430213064984276867563758694b0737253b0526052653270b140b1504132406430b2106498))).map Grid.toRows)
private def box19941_11_gram79_run64 : Option (Grid 12) := box19941_11_gram79_run64Rows.map Grid.ofRows
private theorem box19941_11_gram79_run64_eq : (box19941_11_gram79_run32.bind (run row19941Orientation.signs 32 0x6498427686756375869472532153b0526052653272b150413240643021306498427686756375869472536052653272b140b15041324064302130b21064984276867563758694b073725321536052653272b170b140b1504132406430213064984276867563758694b0737253b0526052653270b140b1504132406430b2106498)) = box19941_11_gram79_run64 := by decide +kernel

private def box19941_11_gram79_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram79_run64.bind (run row19941Orientation.signs 32 0x6498427686756375869472532153b0526052653272b150413240643021306498427686756375869472536052653272b140b15041324064302130b21064984276))).map Grid.toRows)
private def box19941_11_gram79_run96 : Option (Grid 12) := box19941_11_gram79_run96Rows.map Grid.ofRows
private theorem box19941_11_gram79_run96_eq : (box19941_11_gram79_run64.bind (run row19941Orientation.signs 32 0x6498427686756375869472532153b0526052653272b150413240643021306498427686756375869472536052653272b140b15041324064302130b21064984276)) = box19941_11_gram79_run96 := by decide +kernel

private theorem box19941_11_gram79_run : box19941_11_gram78_left.bind (run row19941Orientation.signs 128 0x6498427686756375869472532153b0526052653272b150413240643021306498427686756375869472536052653272b140b15041324064302130b21064984276867563758694b073725321536052653272b170b140b1504132406430213064984276867563758694b0737253b0526052653270b140b1504132406430b21064984276867563758694b07384534253b052653272b170b140b16430b21085b76375b073b052605265325041b21075ba84b7637587b3653274b170b140b1b7a1637571b3b073b052653270b1b7a1a571b21075ba637571b3b073b052653270b1b7a1a571b21075ba71b3b073a5b170b1b7a174baa1b471b3b05254b143b1b7a1b731) = box19941_11_gram79_run96 :=
  run_from_eq row19941Orientation.signs 32 96 0x6498427686756375869472532153b0526052653272b150413240643021306498427686756375869472536052653272b140b15041324064302130b21064984276867563758694b073725321536052653272b170b140b1504132406430213064984276867563758694b0737253b0526052653270b140b1504132406430b21064984276867563758694b07384534253b052653272b170b140b16430b21085b76375b073b052605265325041b21075ba84b7637587b3653274b170b140b1b7a1637571b3b073b052653270b1b7a1a571b21075ba637571b3b073b052653270b1b7a1a571b21075ba71b3b073a5b170b1b7a174baa1b471b3b05254b143b1b7a1b731 box19941_11_gram79_run0_eq (run_from_eq row19941Orientation.signs 32 64 0x6498427686756375869472532153b0526052653272b150413240643021306498427686756375869472536052653272b140b15041324064302130b21064984276867563758694b073725321536052653272b170b140b1504132406430213064984276867563758694b0737253b0526052653270b140b1504132406430b21064984276867563758694b07384534253b052653272b170b140b16430b21085b76375b073b052605265325041b21075ba84b7637587b3653274b170b140b1b7a16375 box19941_11_gram79_run32_eq (run_from_eq row19941Orientation.signs 32 32 0x6498427686756375869472532153b0526052653272b150413240643021306498427686756375869472536052653272b140b15041324064302130b21064984276867563758694b073725321536052653272b170b140b1504132406430213064984276867563758694b0737253b0526052653270b140b1504132406430b2106498 box19941_11_gram79_run64_eq (box19941_11_gram79_run96_eq)))

private def box19941_11_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram79_run96 0 0 3 11 (-124419100516101) false).map Grid.toRows)
private def box19941_11_gram79_left : Option (Grid 12) := box19941_11_gram79_leftRows.map Grid.ofRows
private theorem box19941_11_gram79_left_eq : splitChild? row19941Orientation.signs box19941_11_gram79_run96 0 0 3 11 (-124419100516101) false = box19941_11_gram79_left := by decide +kernel

private def box19941_11_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram79_run96 0 0 3 11 (-124419100516101) true).map Grid.toRows)
private def box19941_11_gram79_right : Option (Grid 12) := box19941_11_gram79_rightRows.map Grid.ofRows
private theorem box19941_11_gram79_right_eq : splitChild? row19941Orientation.signs box19941_11_gram79_run96 0 0 3 11 (-124419100516101) true = box19941_11_gram79_right := by decide +kernel

private def box19941_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram79_left.bind (run row19941Orientation.signs 10 0x649884b7b4a784968675869487b384b374b1b731))).map Grid.toRows)
private def box19941_11_gram80_run0 : Option (Grid 12) := box19941_11_gram80_run0Rows.map Grid.ofRows
private theorem box19941_11_gram80_run0_eq : (box19941_11_gram79_left.bind (run row19941Orientation.signs 10 0x649884b7b4a784968675869487b384b374b1b731)) = box19941_11_gram80_run0 := by decide +kernel

private theorem box19941_11_gram80_run : box19941_11_gram79_left.bind (run row19941Orientation.signs 10 0x649884b7b4a784968675869487b384b374b1b731) = box19941_11_gram80_run0 :=
  box19941_11_gram80_run0_eq

def box19941_11_gram80 : Tree 12 := .close 10 0x649884b7b4a784968675869487b384b374b1b731
private theorem box19941_11_gram80_checked : box19941_11_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram79_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram80_run (by decide +kernel)

private def box19941_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram79_right.bind (run row19941Orientation.signs 26 0x643242b04360634032406498849642768675869487b384b3b07372536043b052653243b172b170b140b1b031324064302130b210))).map Grid.toRows)
private def box19941_11_gram81_run0 : Option (Grid 12) := box19941_11_gram81_run0Rows.map Grid.ofRows
private theorem box19941_11_gram81_run0_eq : (box19941_11_gram79_right.bind (run row19941Orientation.signs 26 0x643242b04360634032406498849642768675869487b384b3b07372536043b052653243b172b170b140b1b031324064302130b210)) = box19941_11_gram81_run0 := by decide +kernel

private theorem box19941_11_gram81_run : box19941_11_gram79_right.bind (run row19941Orientation.signs 26 0x643242b04360634032406498849642768675869487b384b3b07372536043b052653243b172b170b140b1b031324064302130b210) = box19941_11_gram81_run0 :=
  box19941_11_gram81_run0_eq

def box19941_11_gram81 : Tree 12 := .close 26 0x643242b04360634032406498849642768675869487b384b3b07372536043b052653243b172b170b140b1b031324064302130b210
private theorem box19941_11_gram81_checked : box19941_11_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram79_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram81_run (by decide +kernel)

def box19941_11_gram79 : Tree 12 := .split 128 0x6498427686756375869472532153b0526052653272b150413240643021306498427686756375869472536052653272b140b15041324064302130b21064984276867563758694b073725321536052653272b170b140b1504132406430213064984276867563758694b0737253b0526052653270b140b1504132406430b21064984276867563758694b07384534253b052653272b170b140b16430b21085b76375b073b052605265325041b21075ba84b7637587b3653274b170b140b1b7a1637571b3b073b052653270b1b7a1a571b21075ba637571b3b073b052653270b1b7a1a571b21075ba71b3b073a5b170b1b7a174baa1b471b3b05254b143b1b7a1b731 3 11 (-124419100516101) box19941_11_gram80 box19941_11_gram81
private theorem box19941_11_gram79_checked : box19941_11_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram78_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram79_run box19941_11_gram79_left_eq box19941_11_gram79_right_eq box19941_11_gram80_checked box19941_11_gram81_checked

private def box19941_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram78_right.bind (run row19941Orientation.signs 9 0x71b575b475a471b3a5b174b154b1b7a1b731))).map Grid.toRows)
private def box19941_11_gram82_run0 : Option (Grid 12) := box19941_11_gram82_run0Rows.map Grid.ofRows
private theorem box19941_11_gram82_run0_eq : (box19941_11_gram78_right.bind (run row19941Orientation.signs 9 0x71b575b475a471b3a5b174b154b1b7a1b731)) = box19941_11_gram82_run0 := by decide +kernel

private theorem box19941_11_gram82_run : box19941_11_gram78_right.bind (run row19941Orientation.signs 9 0x71b575b475a471b3a5b174b154b1b7a1b731) = box19941_11_gram82_run0 :=
  box19941_11_gram82_run0_eq

def box19941_11_gram82 : Tree 12 := .close 9 0x71b575b475a471b3a5b174b154b1b7a1b731
private theorem box19941_11_gram82_checked : box19941_11_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram78_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram82_run (by decide +kernel)

def box19941_11_gram78 : Tree 12 := .split 14 0x74ba6571b271b73143b7a1b471b3b17374b1b7a1b7a474baa1b474b1 1 11 (33760232073704) box19941_11_gram79 box19941_11_gram82
private theorem box19941_11_gram78_checked : box19941_11_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram70_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram78_run box19941_11_gram78_left_eq box19941_11_gram78_right_eq box19941_11_gram79_checked box19941_11_gram82_checked

def box19941_11_gram70 : Tree 12 := .split 0 0x0 4 11 (89453929917238) box19941_11_gram71 box19941_11_gram78
private theorem box19941_11_gram70_checked : box19941_11_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram68_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram70_run box19941_11_gram70_left_eq box19941_11_gram70_right_eq box19941_11_gram71_checked box19941_11_gram78_checked

def box19941_11_gram68 : Tree 12 := .split 0 0x0 3 11 (-136074157382388) box19941_11_gram69 box19941_11_gram70
theorem box19941_11_gram68_checked : box19941_11_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram68_run box19941_11_gram68_left_eq box19941_11_gram68_right_eq box19941_11_gram69_checked box19941_11_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
