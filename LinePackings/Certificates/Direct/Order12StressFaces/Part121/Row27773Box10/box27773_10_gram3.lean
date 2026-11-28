module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box10.Bounds

/-! # Gram checks for row 27773 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram2_left.bind (run row27773Orientation.signs 32 0x905363727632a7819540b2647354715490537532423140315321435032502150954073549053637263524351403153215021435032502150a2657532435153215021325021505210))).map Grid.toRows)
private def box27773_10_gram3_run0 : Option (Grid 12) := box27773_10_gram3_run0Rows.map Grid.ofRows
private theorem box27773_10_gram3_run0_eq : (box27773_10_gram2_left.bind (run row27773Orientation.signs 32 0x905363727632a7819540b2647354715490537532423140315321435032502150954073549053637263524351403153215021435032502150a2657532435153215021325021505210)) = box27773_10_gram3_run0 := by decide +kernel

private def box27773_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram3_run0.bind (run row27773Orientation.signs 4 0x905363727632a781))).map Grid.toRows)
private def box27773_10_gram3_run32 : Option (Grid 12) := box27773_10_gram3_run32Rows.map Grid.ofRows
private theorem box27773_10_gram3_run32_eq : (box27773_10_gram3_run0.bind (run row27773Orientation.signs 4 0x905363727632a781)) = box27773_10_gram3_run32 := by decide +kernel

private theorem box27773_10_gram3_run : box27773_10_gram2_left.bind (run row27773Orientation.signs 36 0x905363727632a7819540b2647354715490537532423140315321435032502150954073549053637263524351403153215021435032502150a2657532435153215021325021505210) = box27773_10_gram3_run32 :=
  run_from_eq row27773Orientation.signs 32 4 0x905363727632a7819540b2647354715490537532423140315321435032502150954073549053637263524351403153215021435032502150a2657532435153215021325021505210 box27773_10_gram3_run0_eq (box27773_10_gram3_run32_eq)

private def box27773_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram3_run32 0 0 0 5 (54476442954586) false).map Grid.toRows)
private def box27773_10_gram3_left : Option (Grid 12) := box27773_10_gram3_leftRows.map Grid.ofRows
private theorem box27773_10_gram3_left_eq : splitChild? row27773Orientation.signs box27773_10_gram3_run32 0 0 0 5 (54476442954586) false = box27773_10_gram3_left := by decide +kernel

private def box27773_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram3_run32 0 0 0 5 (54476442954586) true).map Grid.toRows)
private def box27773_10_gram3_right : Option (Grid 12) := box27773_10_gram3_rightRows.map Grid.ofRows
private theorem box27773_10_gram3_right_eq : splitChild? row27773Orientation.signs box27773_10_gram3_run32 0 0 0 5 (54476442954586) true = box27773_10_gram3_right := by decide +kernel

private def box27773_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram3_left.bind (run row27773Orientation.signs 18 0xb0a5b065a065b593a08360536372b362a35263528032a271532150213250215095405210))).map Grid.toRows)
private def box27773_10_gram4_run0 : Option (Grid 12) := box27773_10_gram4_run0Rows.map Grid.ofRows
private theorem box27773_10_gram4_run0_eq : (box27773_10_gram3_left.bind (run row27773Orientation.signs 18 0xb0a5b065a065b593a08360536372b362a35263528032a271532150213250215095405210)) = box27773_10_gram4_run0 := by decide +kernel

private theorem box27773_10_gram4_run : box27773_10_gram3_left.bind (run row27773Orientation.signs 18 0xb0a5b065a065b593a08360536372b362a35263528032a271532150213250215095405210) = box27773_10_gram4_run0 :=
  box27773_10_gram4_run0_eq

def box27773_10_gram4 : Tree 12 := .close 18 0xb0a5b065a065b593a08360536372b362a35263528032a271532150213250215095405210
private theorem box27773_10_gram4_checked : box27773_10_gram4.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box27773_10_gram4_run (by decide +kernel)

private def box27773_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram3_right.bind (run row27773Orientation.signs 32 0xba74b764a7547632b7a1a781a4b0b490b190a4506350b0a5a0b460b4b0a4b0647154b593b193a083b362a3526352b052a271b490a4509150752052b6b2a5b165a065b064b593a08390536072b362a352b0526052a781a271b4909540a2b6b2a5b06571547054b59390536072b362b052a781a671a27195407520a2b6b2a57094975471547054b5939053b3627632753261328032a781a671a2719540b264735471549053637263526152763275326132435140514231732153214350325021509540))).map Grid.toRows)
private def box27773_10_gram5_run0 : Option (Grid 12) := box27773_10_gram5_run0Rows.map Grid.ofRows
private theorem box27773_10_gram5_run0_eq : (box27773_10_gram3_right.bind (run row27773Orientation.signs 32 0xba74b764a7547632b7a1a781a4b0b490b190a4506350b0a5a0b460b4b0a4b0647154b593b193a083b362a3526352b052a271b490a4509150752052b6b2a5b165a065b064b593a08390536072b362a352b0526052a781a271b4909540a2b6b2a5b06571547054b59390536072b362b052a781a671a27195407520a2b6b2a57094975471547054b5939053b3627632753261328032a781a671a2719540b264735471549053637263526152763275326132435140514231732153214350325021509540)) = box27773_10_gram5_run0 := by decide +kernel

private def box27773_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram5_run0.bind (run row27773Orientation.signs 32 0xba74b764a7547632b7a1a781a4b0b490b190a4506350b0a5a0b460b4b0a4b0647154b593b193a083b362a3526352b052a271b490a4509150752052b6b2a5b165a065b064b593a08390536072b362a352b0526052a781a271b4909540a2b6b2a5b06571547054b59390536072b362b052a781a671a27195407520a2b6b2a570949754))).map Grid.toRows)
private def box27773_10_gram5_run32 : Option (Grid 12) := box27773_10_gram5_run32Rows.map Grid.ofRows
private theorem box27773_10_gram5_run32_eq : (box27773_10_gram5_run0.bind (run row27773Orientation.signs 32 0xba74b764a7547632b7a1a781a4b0b490b190a4506350b0a5a0b460b4b0a4b0647154b593b193a083b362a3526352b052a271b490a4509150752052b6b2a5b165a065b064b593a08390536072b362a352b0526052a781a271b4909540a2b6b2a5b06571547054b59390536072b362b052a781a671a27195407520a2b6b2a570949754)) = box27773_10_gram5_run32 := by decide +kernel

private def box27773_10_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram5_run32.bind (run row27773Orientation.signs 32 0xba74b764a7547632b7a1a781a4b0b490b190a4506350b0a5a0b460b4b0a4b0647154b593b193a083b362a3526352b052a271b490a4509150752052b6b2a5b165a065))).map Grid.toRows)
private def box27773_10_gram5_run64 : Option (Grid 12) := box27773_10_gram5_run64Rows.map Grid.ofRows
private theorem box27773_10_gram5_run64_eq : (box27773_10_gram5_run32.bind (run row27773Orientation.signs 32 0xba74b764a7547632b7a1a781a4b0b490b190a4506350b0a5a0b460b4b0a4b0647154b593b193a083b362a3526352b052a271b490a4509150752052b6b2a5b165a065)) = box27773_10_gram5_run64 := by decide +kernel

private def box27773_10_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram5_run64.bind (run row27773Orientation.signs 1 0xba74))).map Grid.toRows)
private def box27773_10_gram5_run96 : Option (Grid 12) := box27773_10_gram5_run96Rows.map Grid.ofRows
private theorem box27773_10_gram5_run96_eq : (box27773_10_gram5_run64.bind (run row27773Orientation.signs 1 0xba74)) = box27773_10_gram5_run96 := by decide +kernel

private theorem box27773_10_gram5_run : box27773_10_gram3_right.bind (run row27773Orientation.signs 97 0xba74b764a7547632b7a1a781a4b0b490b190a4506350b0a5a0b460b4b0a4b0647154b593b193a083b362a3526352b052a271b490a4509150752052b6b2a5b165a065b064b593a08390536072b362a352b0526052a781a271b4909540a2b6b2a5b06571547054b59390536072b362b052a781a671a27195407520a2b6b2a57094975471547054b5939053b3627632753261328032a781a671a2719540b264735471549053637263526152763275326132435140514231732153214350325021509540) = box27773_10_gram5_run96 :=
  run_from_eq row27773Orientation.signs 32 65 0xba74b764a7547632b7a1a781a4b0b490b190a4506350b0a5a0b460b4b0a4b0647154b593b193a083b362a3526352b052a271b490a4509150752052b6b2a5b165a065b064b593a08390536072b362a352b0526052a781a271b4909540a2b6b2a5b06571547054b59390536072b362b052a781a671a27195407520a2b6b2a57094975471547054b5939053b3627632753261328032a781a671a2719540b264735471549053637263526152763275326132435140514231732153214350325021509540 box27773_10_gram5_run0_eq (run_from_eq row27773Orientation.signs 32 33 0xba74b764a7547632b7a1a781a4b0b490b190a4506350b0a5a0b460b4b0a4b0647154b593b193a083b362a3526352b052a271b490a4509150752052b6b2a5b165a065b064b593a08390536072b362a352b0526052a781a271b4909540a2b6b2a5b06571547054b59390536072b362b052a781a671a27195407520a2b6b2a570949754 box27773_10_gram5_run32_eq (run_from_eq row27773Orientation.signs 32 1 0xba74b764a7547632b7a1a781a4b0b490b190a4506350b0a5a0b460b4b0a4b0647154b593b193a083b362a3526352b052a271b490a4509150752052b6b2a5b165a065 box27773_10_gram5_run64_eq (box27773_10_gram5_run96_eq)))

def box27773_10_gram5 : Tree 12 := .close 97 0xba74b764a7547632b7a1a781a4b0b490b190a4506350b0a5a0b460b4b0a4b0647154b593b193a083b362a3526352b052a271b490a4509150752052b6b2a5b165a065b064b593a08390536072b362a352b0526052a781a271b4909540a2b6b2a5b06571547054b59390536072b362b052a781a671a27195407520a2b6b2a57094975471547054b5939053b3627632753261328032a781a671a2719540b264735471549053637263526152763275326132435140514231732153214350325021509540
private theorem box27773_10_gram5_checked : box27773_10_gram5.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box27773_10_gram5_run (by decide +kernel)

def box27773_10_gram3 : Tree 12 := .split 36 0x905363727632a7819540b2647354715490537532423140315321435032502150954073549053637263524351403153215021435032502150a2657532435153215021325021505210 0 5 (54476442954586) box27773_10_gram4 box27773_10_gram5
theorem box27773_10_gram3_checked : box27773_10_gram3.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box27773_10_gram3_run box27773_10_gram3_left_eq box27773_10_gram3_right_eq box27773_10_gram4_checked box27773_10_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
