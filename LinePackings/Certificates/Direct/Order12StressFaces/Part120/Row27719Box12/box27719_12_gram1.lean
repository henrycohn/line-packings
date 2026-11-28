module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box12.Bounds

/-! # Gram checks for row 27719 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_12_gram1_run : box27719_12_gram0_left.bind (run row27719Orientation.signs 0 0x0) = box27719_12_gram0_left :=
  run_from_zero row27719Orientation.signs 0 box27719_12_gram0_left

private def box27719_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram0_left 0 0 1 6 (119621583717204) false).map Grid.toRows)
private def box27719_12_gram1_left : Option (Grid 12) := box27719_12_gram1_leftRows.map Grid.ofRows
private theorem box27719_12_gram1_left_eq : splitChild? row27719Orientation.signs box27719_12_gram0_left 0 0 1 6 (119621583717204) false = box27719_12_gram1_left := by decide +kernel

private def box27719_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram0_left 0 0 1 6 (119621583717204) true).map Grid.toRows)
private def box27719_12_gram1_right : Option (Grid 12) := box27719_12_gram1_rightRows.map Grid.ofRows
private theorem box27719_12_gram1_right_eq : splitChild? row27719Orientation.signs box27719_12_gram0_left 0 0 1 6 (119621583717204) true = box27719_12_gram1_right := by decide +kernel

private def box27719_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram1_left.bind (run row27719Orientation.signs 18 0xb062b265a98360835263631052b6a386b26552b6b26560835263631052b6608380616310))).map Grid.toRows)
private def box27719_12_gram2_run0 : Option (Grid 12) := box27719_12_gram2_run0Rows.map Grid.ofRows
private theorem box27719_12_gram2_run0_eq : (box27719_12_gram1_left.bind (run row27719Orientation.signs 18 0xb062b265a98360835263631052b6a386b26552b6b26560835263631052b6608380616310)) = box27719_12_gram2_run0 := by decide +kernel

private theorem box27719_12_gram2_run : box27719_12_gram1_left.bind (run row27719Orientation.signs 18 0xb062b265a98360835263631052b6a386b26552b6b26560835263631052b6608380616310) = box27719_12_gram2_run0 :=
  box27719_12_gram2_run0_eq

private def box27719_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram2_run0 0 0 1 6 (75137100611486) false).map Grid.toRows)
private def box27719_12_gram2_left : Option (Grid 12) := box27719_12_gram2_leftRows.map Grid.ofRows
private theorem box27719_12_gram2_left_eq : splitChild? row27719Orientation.signs box27719_12_gram2_run0 0 0 1 6 (75137100611486) false = box27719_12_gram2_left := by decide +kernel

private def box27719_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram2_run0 0 0 1 6 (75137100611486) true).map Grid.toRows)
private def box27719_12_gram2_right : Option (Grid 12) := box27719_12_gram2_rightRows.map Grid.ofRows
private theorem box27719_12_gram2_right_eq : splitChild? row27719Orientation.signs box27719_12_gram2_run0 0 0 1 6 (75137100611486) true = box27719_12_gram2_right := by decide +kernel

private def box27719_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram2_left.bind (run row27719Orientation.signs 13 0x613063b9b3a8b3a6a386ba65b36596a36083a653ba6180616310))).map Grid.toRows)
private def box27719_12_gram3_run0 : Option (Grid 12) := box27719_12_gram3_run0Rows.map Grid.ofRows
private theorem box27719_12_gram3_run0_eq : (box27719_12_gram2_left.bind (run row27719Orientation.signs 13 0x613063b9b3a8b3a6a386ba65b36596a36083a653ba6180616310)) = box27719_12_gram3_run0 := by decide +kernel

private theorem box27719_12_gram3_run : box27719_12_gram2_left.bind (run row27719Orientation.signs 13 0x613063b9b3a8b3a6a386ba65b36596a36083a653ba6180616310) = box27719_12_gram3_run0 :=
  box27719_12_gram3_run0_eq

def box27719_12_gram3 : Tree 12 := .close 13 0x613063b9b3a8b3a6a386ba65b36596a36083a653ba6180616310
private theorem box27719_12_gram3_checked : box27719_12_gram3.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram3_run (by decide +kernel)

private def box27719_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram2_right.bind (run row27719Orientation.signs 32 0xb186b16586b1863081306130631063b9b3a8a386ba65b365968360838063a653631063b9b36598b3608363b9b3a8ba6596a386b1ba61b3106310b165a1656083a653b06180616310))).map Grid.toRows)
private def box27719_12_gram4_run0 : Option (Grid 12) := box27719_12_gram4_run0Rows.map Grid.ofRows
private theorem box27719_12_gram4_run0_eq : (box27719_12_gram2_right.bind (run row27719Orientation.signs 32 0xb186b16586b1863081306130631063b9b3a8a386ba65b365968360838063a653631063b9b36598b3608363b9b3a8ba6596a386b1ba61b3106310b165a1656083a653b06180616310)) = box27719_12_gram4_run0 := by decide +kernel

private def box27719_12_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram4_run0.bind (run row27719Orientation.signs 4 0xb186b16586b18630))).map Grid.toRows)
private def box27719_12_gram4_run32 : Option (Grid 12) := box27719_12_gram4_run32Rows.map Grid.ofRows
private theorem box27719_12_gram4_run32_eq : (box27719_12_gram4_run0.bind (run row27719Orientation.signs 4 0xb186b16586b18630)) = box27719_12_gram4_run32 := by decide +kernel

private theorem box27719_12_gram4_run : box27719_12_gram2_right.bind (run row27719Orientation.signs 36 0xb186b16586b1863081306130631063b9b3a8a386ba65b365968360838063a653631063b9b36598b3608363b9b3a8ba6596a386b1ba61b3106310b165a1656083a653b06180616310) = box27719_12_gram4_run32 :=
  run_from_eq row27719Orientation.signs 32 4 0xb186b16586b1863081306130631063b9b3a8a386ba65b365968360838063a653631063b9b36598b3608363b9b3a8ba6596a386b1ba61b3106310b165a1656083a653b06180616310 box27719_12_gram4_run0_eq (box27719_12_gram4_run32_eq)

def box27719_12_gram4 : Tree 12 := .close 36 0xb186b16586b1863081306130631063b9b3a8a386ba65b365968360838063a653631063b9b36598b3608363b9b3a8ba6596a386b1ba61b3106310b165a1656083a653b06180616310
private theorem box27719_12_gram4_checked : box27719_12_gram4.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram4_run (by decide +kernel)

def box27719_12_gram2 : Tree 12 := .split 18 0xb062b265a98360835263631052b6a386b26552b6b26560835263631052b6608380616310 1 6 (75137100611486) box27719_12_gram3 box27719_12_gram4
private theorem box27719_12_gram2_checked : box27719_12_gram2.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram2_run box27719_12_gram2_left_eq box27719_12_gram2_right_eq box27719_12_gram3_checked box27719_12_gram4_checked

private def box27719_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram1_right.bind (run row27719Orientation.signs 32 0xb065806440b15061602121602130612064103210b16560212160213061203210602121306120321064b984b1216096502130b210321084b9b165b06550616021b4902160213061203210b06550616021213061203210213032102160))).map Grid.toRows)
private def box27719_12_gram5_run0 : Option (Grid 12) := box27719_12_gram5_run0Rows.map Grid.ofRows
private theorem box27719_12_gram5_run0_eq : (box27719_12_gram1_right.bind (run row27719Orientation.signs 32 0xb065806440b15061602121602130612064103210b16560212160213061203210602121306120321064b984b1216096502130b210321084b9b165b06550616021b4902160213061203210b06550616021213061203210213032102160)) = box27719_12_gram5_run0 := by decide +kernel

private def box27719_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram5_run0.bind (run row27719Orientation.signs 14 0xb065806440b15061602121602130612064103210b165602121602130))).map Grid.toRows)
private def box27719_12_gram5_run32 : Option (Grid 12) := box27719_12_gram5_run32Rows.map Grid.ofRows
private theorem box27719_12_gram5_run32_eq : (box27719_12_gram5_run0.bind (run row27719Orientation.signs 14 0xb065806440b15061602121602130612064103210b165602121602130)) = box27719_12_gram5_run32 := by decide +kernel

private theorem box27719_12_gram5_run : box27719_12_gram1_right.bind (run row27719Orientation.signs 46 0xb065806440b15061602121602130612064103210b16560212160213061203210602121306120321064b984b1216096502130b210321084b9b165b06550616021b4902160213061203210b06550616021213061203210213032102160) = box27719_12_gram5_run32 :=
  run_from_eq row27719Orientation.signs 32 14 0xb065806440b15061602121602130612064103210b16560212160213061203210602121306120321064b984b1216096502130b210321084b9b165b06550616021b4902160213061203210b06550616021213061203210213032102160 box27719_12_gram5_run0_eq (box27719_12_gram5_run32_eq)

private def box27719_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram5_run32 0 0 0 6 (84972170552246) false).map Grid.toRows)
private def box27719_12_gram5_left : Option (Grid 12) := box27719_12_gram5_leftRows.map Grid.ofRows
private theorem box27719_12_gram5_left_eq : splitChild? row27719Orientation.signs box27719_12_gram5_run32 0 0 0 6 (84972170552246) false = box27719_12_gram5_left := by decide +kernel

private def box27719_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram5_run32 0 0 0 6 (84972170552246) true).map Grid.toRows)
private def box27719_12_gram5_right : Option (Grid 12) := box27719_12_gram5_rightRows.map Grid.ofRows
private theorem box27719_12_gram5_right_eq : splitChild? row27719Orientation.signs box27719_12_gram5_run32 0 0 0 6 (84972170552246) true = box27719_12_gram5_right := by decide +kernel

private def box27719_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram5_left.bind (run row27719Orientation.signs 8 0xb64164b0b4906480b460846061206410))).map Grid.toRows)
private def box27719_12_gram6_run0 : Option (Grid 12) := box27719_12_gram6_run0Rows.map Grid.ofRows
private theorem box27719_12_gram6_run0_eq : (box27719_12_gram5_left.bind (run row27719Orientation.signs 8 0xb64164b0b4906480b460846061206410)) = box27719_12_gram6_run0 := by decide +kernel

private theorem box27719_12_gram6_run : box27719_12_gram5_left.bind (run row27719Orientation.signs 8 0xb64164b0b4906480b460846061206410) = box27719_12_gram6_run0 :=
  box27719_12_gram6_run0_eq

def box27719_12_gram6 : Tree 12 := .close 8 0xb64164b0b4906480b460846061206410
private theorem box27719_12_gram6_checked : box27719_12_gram6.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram6_run (by decide +kernel)

private def box27719_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram5_right.bind (run row27719Orientation.signs 32 0xb460b4506420542042a752b650b6b06560b4b083a463b263a2635263a47264b140b1506142314031b490b240642063206120b310431063b943b9a3b842a750b696a3a983b083a463a263a953b3215321b490321063b9a3b8b3a8a386ba65b165b0655263ba53a65364b140b1b261526150614231b32121306320612064103210b165b065b26150619650435021306120321054b140b1b4905490216021303210))).map Grid.toRows)
private def box27719_12_gram7_run0 : Option (Grid 12) := box27719_12_gram7_run0Rows.map Grid.ofRows
private theorem box27719_12_gram7_run0_eq : (box27719_12_gram5_right.bind (run row27719Orientation.signs 32 0xb460b4506420542042a752b650b6b06560b4b083a463b263a2635263a47264b140b1506142314031b490b240642063206120b310431063b943b9a3b842a750b696a3a983b083a463a263a953b3215321b490321063b9a3b8b3a8a386ba65b165b0655263ba53a65364b140b1b261526150614231b32121306320612064103210b165b065b26150619650435021306120321054b140b1b4905490216021303210)) = box27719_12_gram7_run0 := by decide +kernel

private def box27719_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram7_run0.bind (run row27719Orientation.signs 32 0xb460b4506420542042a752b650b6b06560b4b083a463b263a2635263a47264b140b1506142314031b490b240642063206120b310431063b943b9a3b842a750b696a3a983b083a463a263a953b3215321b490321063b9a3b8b3a8a386ba65b165))).map Grid.toRows)
private def box27719_12_gram7_run32 : Option (Grid 12) := box27719_12_gram7_run32Rows.map Grid.ofRows
private theorem box27719_12_gram7_run32_eq : (box27719_12_gram7_run0.bind (run row27719Orientation.signs 32 0xb460b4506420542042a752b650b6b06560b4b083a463b263a2635263a47264b140b1506142314031b490b240642063206120b310431063b943b9a3b842a750b696a3a983b083a463a263a953b3215321b490321063b9a3b8b3a8a386ba65b165)) = box27719_12_gram7_run32 := by decide +kernel

private def box27719_12_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram7_run32.bind (run row27719Orientation.signs 16 0xb460b4506420542042a752b650b6b06560b4b083a463b263a2635263a47264b1))).map Grid.toRows)
private def box27719_12_gram7_run64 : Option (Grid 12) := box27719_12_gram7_run64Rows.map Grid.ofRows
private theorem box27719_12_gram7_run64_eq : (box27719_12_gram7_run32.bind (run row27719Orientation.signs 16 0xb460b4506420542042a752b650b6b06560b4b083a463b263a2635263a47264b1)) = box27719_12_gram7_run64 := by decide +kernel

private theorem box27719_12_gram7_run : box27719_12_gram5_right.bind (run row27719Orientation.signs 80 0xb460b4506420542042a752b650b6b06560b4b083a463b263a2635263a47264b140b1506142314031b490b240642063206120b310431063b943b9a3b842a750b696a3a983b083a463a263a953b3215321b490321063b9a3b8b3a8a386ba65b165b0655263ba53a65364b140b1b261526150614231b32121306320612064103210b165b065b26150619650435021306120321054b140b1b4905490216021303210) = box27719_12_gram7_run64 :=
  run_from_eq row27719Orientation.signs 32 48 0xb460b4506420542042a752b650b6b06560b4b083a463b263a2635263a47264b140b1506142314031b490b240642063206120b310431063b943b9a3b842a750b696a3a983b083a463a263a953b3215321b490321063b9a3b8b3a8a386ba65b165b0655263ba53a65364b140b1b261526150614231b32121306320612064103210b165b065b26150619650435021306120321054b140b1b4905490216021303210 box27719_12_gram7_run0_eq (run_from_eq row27719Orientation.signs 32 16 0xb460b4506420542042a752b650b6b06560b4b083a463b263a2635263a47264b140b1506142314031b490b240642063206120b310431063b943b9a3b842a750b696a3a983b083a463a263a953b3215321b490321063b9a3b8b3a8a386ba65b165 box27719_12_gram7_run32_eq (box27719_12_gram7_run64_eq))

def box27719_12_gram7 : Tree 12 := .close 80 0xb460b4506420542042a752b650b6b06560b4b083a463b263a2635263a47264b140b1506142314031b490b240642063206120b310431063b943b9a3b842a750b696a3a983b083a463a263a953b3215321b490321063b9a3b8b3a8a386ba65b165b0655263ba53a65364b140b1b261526150614231b32121306320612064103210b165b065b26150619650435021306120321054b140b1b4905490216021303210
private theorem box27719_12_gram7_checked : box27719_12_gram7.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram7_run (by decide +kernel)

def box27719_12_gram5 : Tree 12 := .split 46 0xb065806440b15061602121602130612064103210b16560212160213061203210602121306120321064b984b1216096502130b210321084b9b165b06550616021b4902160213061203210b06550616021213061203210213032102160 0 6 (84972170552246) box27719_12_gram6 box27719_12_gram7
private theorem box27719_12_gram5_checked : box27719_12_gram5.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram5_run box27719_12_gram5_left_eq box27719_12_gram5_right_eq box27719_12_gram6_checked box27719_12_gram7_checked

def box27719_12_gram1 : Tree 12 := .split 0 0x0 1 6 (119621583717204) box27719_12_gram2 box27719_12_gram5
theorem box27719_12_gram1_checked : box27719_12_gram1.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram1_run box27719_12_gram1_left_eq box27719_12_gram1_right_eq box27719_12_gram2_checked box27719_12_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
