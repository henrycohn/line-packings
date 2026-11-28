module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box08.Bounds

/-! # Gram checks for row 27773 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram2_left.bind (run row27773Orientation.signs 32 0x9754a0839753925395409053637275328032a7819540b264735471549053a35263527532a43242314031a321732153214350325021509540a26590537642a2714351a05153215021325021505210))).map Grid.toRows)
private def box27773_8_gram3_run0 : Option (Grid 12) := box27773_8_gram3_run0Rows.map Grid.ofRows
private theorem box27773_8_gram3_run0_eq : (box27773_8_gram2_left.bind (run row27773Orientation.signs 32 0x9754a0839753925395409053637275328032a7819540b264735471549053a35263527532a43242314031a321732153214350325021509540a26590537642a2714351a05153215021325021505210)) = box27773_8_gram3_run0 := by decide +kernel

private def box27773_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram3_run0.bind (run row27773Orientation.signs 7 0x9754a08397539253954090536372))).map Grid.toRows)
private def box27773_8_gram3_run32 : Option (Grid 12) := box27773_8_gram3_run32Rows.map Grid.ofRows
private theorem box27773_8_gram3_run32_eq : (box27773_8_gram3_run0.bind (run row27773Orientation.signs 7 0x9754a08397539253954090536372)) = box27773_8_gram3_run32 := by decide +kernel

private theorem box27773_8_gram3_run : box27773_8_gram2_left.bind (run row27773Orientation.signs 39 0x9754a0839753925395409053637275328032a7819540b264735471549053a35263527532a43242314031a321732153214350325021509540a26590537642a2714351a05153215021325021505210) = box27773_8_gram3_run32 :=
  run_from_eq row27773Orientation.signs 32 7 0x9754a0839753925395409053637275328032a7819540b264735471549053a35263527532a43242314031a321732153214350325021509540a26590537642a2714351a05153215021325021505210 box27773_8_gram3_run0_eq (box27773_8_gram3_run32_eq)

private def box27773_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram3_run32 0 0 0 5 (52400859785558) false).map Grid.toRows)
private def box27773_8_gram3_left : Option (Grid 12) := box27773_8_gram3_leftRows.map Grid.ofRows
private theorem box27773_8_gram3_left_eq : splitChild? row27773Orientation.signs box27773_8_gram3_run32 0 0 0 5 (52400859785558) false = box27773_8_gram3_left := by decide +kernel

private def box27773_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram3_run32 0 0 0 5 (52400859785558) true).map Grid.toRows)
private def box27773_8_gram3_right : Option (Grid 12) := box27773_8_gram3_rightRows.map Grid.ofRows
private theorem box27773_8_gram3_right_eq : splitChild? row27773Orientation.signs box27773_8_gram3_run32 0 0 0 5 (52400859785558) true = box27773_8_gram3_right := by decide +kernel

private def box27773_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram3_left.bind (run row27773Orientation.signs 14 0xb0a5b065b593a08360536372b362a352635253215021325021505210))).map Grid.toRows)
private def box27773_8_gram4_run0 : Option (Grid 12) := box27773_8_gram4_run0Rows.map Grid.ofRows
private theorem box27773_8_gram4_run0_eq : (box27773_8_gram3_left.bind (run row27773Orientation.signs 14 0xb0a5b065b593a08360536372b362a352635253215021325021505210)) = box27773_8_gram4_run0 := by decide +kernel

private theorem box27773_8_gram4_run : box27773_8_gram3_left.bind (run row27773Orientation.signs 14 0xb0a5b065b593a08360536372b362a352635253215021325021505210) = box27773_8_gram4_run0 :=
  box27773_8_gram4_run0_eq

def box27773_8_gram4 : Tree 12 := .close 14 0xb0a5b065b593a08360536372b362a352635253215021325021505210
private theorem box27773_8_gram4_checked : box27773_8_gram4.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box27773_8_gram4_run (by decide +kernel)

private def box27773_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram3_right.bind (run row27773Orientation.signs 32 0xa486a476847686a5a465a6b4867276328271b490a450a640853060a5b065a06573647154b593a08390536072b362a352b052763285328032a271a450a64095407520a2b6b2a57094975471547054b59390536072b362a781a271a64095407520b37670947364b264975471547054a0839053b7926372a3526352605276327532a27182714051423173215321a45043509250325021509540))).map Grid.toRows)
private def box27773_8_gram5_run0 : Option (Grid 12) := box27773_8_gram5_run0Rows.map Grid.ofRows
private theorem box27773_8_gram5_run0_eq : (box27773_8_gram3_right.bind (run row27773Orientation.signs 32 0xa486a476847686a5a465a6b4867276328271b490a450a640853060a5b065a06573647154b593a08390536072b362a352b052763285328032a271a450a64095407520a2b6b2a57094975471547054b59390536072b362a781a271a64095407520b37670947364b264975471547054a0839053b7926372a3526352605276327532a27182714051423173215321a45043509250325021509540)) = box27773_8_gram5_run0 := by decide +kernel

private def box27773_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram5_run0.bind (run row27773Orientation.signs 32 0xa486a476847686a5a465a6b4867276328271b490a450a640853060a5b065a06573647154b593a08390536072b362a352b052763285328032a271a450a64095407520a2b6b2a57094975471547054b59390536072b362a781))).map Grid.toRows)
private def box27773_8_gram5_run32 : Option (Grid 12) := box27773_8_gram5_run32Rows.map Grid.ofRows
private theorem box27773_8_gram5_run32_eq : (box27773_8_gram5_run0.bind (run row27773Orientation.signs 32 0xa486a476847686a5a465a6b4867276328271b490a450a640853060a5b065a06573647154b593a08390536072b362a352b052763285328032a271a450a64095407520a2b6b2a57094975471547054b59390536072b362a781)) = box27773_8_gram5_run32 := by decide +kernel

private def box27773_8_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram5_run32.bind (run row27773Orientation.signs 12 0xa486a476847686a5a465a6b4867276328271b490a450a640))).map Grid.toRows)
private def box27773_8_gram5_run64 : Option (Grid 12) := box27773_8_gram5_run64Rows.map Grid.ofRows
private theorem box27773_8_gram5_run64_eq : (box27773_8_gram5_run32.bind (run row27773Orientation.signs 12 0xa486a476847686a5a465a6b4867276328271b490a450a640)) = box27773_8_gram5_run64 := by decide +kernel

private theorem box27773_8_gram5_run : box27773_8_gram3_right.bind (run row27773Orientation.signs 76 0xa486a476847686a5a465a6b4867276328271b490a450a640853060a5b065a06573647154b593a08390536072b362a352b052763285328032a271a450a64095407520a2b6b2a57094975471547054b59390536072b362a781a271a64095407520b37670947364b264975471547054a0839053b7926372a3526352605276327532a27182714051423173215321a45043509250325021509540) = box27773_8_gram5_run64 :=
  run_from_eq row27773Orientation.signs 32 44 0xa486a476847686a5a465a6b4867276328271b490a450a640853060a5b065a06573647154b593a08390536072b362a352b052763285328032a271a450a64095407520a2b6b2a57094975471547054b59390536072b362a781a271a64095407520b37670947364b264975471547054a0839053b7926372a3526352605276327532a27182714051423173215321a45043509250325021509540 box27773_8_gram5_run0_eq (run_from_eq row27773Orientation.signs 32 12 0xa486a476847686a5a465a6b4867276328271b490a450a640853060a5b065a06573647154b593a08390536072b362a352b052763285328032a271a450a64095407520a2b6b2a57094975471547054b59390536072b362a781 box27773_8_gram5_run32_eq (box27773_8_gram5_run64_eq))

def box27773_8_gram5 : Tree 12 := .close 76 0xa486a476847686a5a465a6b4867276328271b490a450a640853060a5b065a06573647154b593a08390536072b362a352b052763285328032a271a450a64095407520a2b6b2a57094975471547054b59390536072b362a781a271a64095407520b37670947364b264975471547054a0839053b7926372a3526352605276327532a27182714051423173215321a45043509250325021509540
private theorem box27773_8_gram5_checked : box27773_8_gram5.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box27773_8_gram5_run (by decide +kernel)

def box27773_8_gram3 : Tree 12 := .split 39 0x9754a0839753925395409053637275328032a7819540b264735471549053a35263527532a43242314031a321732153214350325021509540a26590537642a2714351a05153215021325021505210 0 5 (52400859785558) box27773_8_gram4 box27773_8_gram5
theorem box27773_8_gram3_checked : box27773_8_gram3.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box27773_8_gram3_run box27773_8_gram3_left_eq box27773_8_gram3_right_eq box27773_8_gram4_checked box27773_8_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
