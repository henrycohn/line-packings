module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram484_right.bind (run row36647Orientation.signs 4 0x76a5a75221a5a265))).map Grid.toRows)
private def box36647_12_gram560_run0 : Option (Grid 11) := box36647_12_gram560_run0Rows.map Grid.ofRows
private theorem box36647_12_gram560_run0_eq : (box36647_12_gram484_right.bind (run row36647Orientation.signs 4 0x76a5a75221a5a265)) = box36647_12_gram560_run0 := by decide +kernel

private theorem box36647_12_gram560_run : box36647_12_gram484_right.bind (run row36647Orientation.signs 4 0x76a5a75221a5a265) = box36647_12_gram560_run0 :=
  box36647_12_gram560_run0_eq

private def box36647_12_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram560_run0 0 0 4 5 (25825980293135) false).map Grid.toRows)
private def box36647_12_gram560_left : Option (Grid 11) := box36647_12_gram560_leftRows.map Grid.ofRows
private theorem box36647_12_gram560_left_eq : splitChild? row36647Orientation.signs box36647_12_gram560_run0 0 0 4 5 (25825980293135) false = box36647_12_gram560_left := by decide +kernel

private def box36647_12_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram560_run0 0 0 4 5 (25825980293135) true).map Grid.toRows)
private def box36647_12_gram560_right : Option (Grid 11) := box36647_12_gram560_rightRows.map Grid.ofRows
private theorem box36647_12_gram560_right_eq : splitChild? row36647Orientation.signs box36647_12_gram560_run0 0 0 4 5 (25825980293135) true = box36647_12_gram560_right := by decide +kernel

private def box36647_12_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram560_left.bind (run row36647Orientation.signs 3 0x9154a4514051))).map Grid.toRows)
private def box36647_12_gram561_run0 : Option (Grid 11) := box36647_12_gram561_run0Rows.map Grid.ofRows
private theorem box36647_12_gram561_run0_eq : (box36647_12_gram560_left.bind (run row36647Orientation.signs 3 0x9154a4514051)) = box36647_12_gram561_run0 := by decide +kernel

private theorem box36647_12_gram561_run : box36647_12_gram560_left.bind (run row36647Orientation.signs 3 0x9154a4514051) = box36647_12_gram561_run0 :=
  box36647_12_gram561_run0_eq

private def box36647_12_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram561_run0 0 0 4 6 (-174951694146126) false).map Grid.toRows)
private def box36647_12_gram561_left : Option (Grid 11) := box36647_12_gram561_leftRows.map Grid.ofRows
private theorem box36647_12_gram561_left_eq : splitChild? row36647Orientation.signs box36647_12_gram561_run0 0 0 4 6 (-174951694146126) false = box36647_12_gram561_left := by decide +kernel

private def box36647_12_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram561_run0 0 0 4 6 (-174951694146126) true).map Grid.toRows)
private def box36647_12_gram561_right : Option (Grid 11) := box36647_12_gram561_rightRows.map Grid.ofRows
private theorem box36647_12_gram561_right_eq : splitChild? row36647Orientation.signs box36647_12_gram561_run0 0 0 4 6 (-174951694146126) true = box36647_12_gram561_right := by decide +kernel

private def box36647_12_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram561_left.bind (run row36647Orientation.signs 7 0x8230429785a67496746586946194))).map Grid.toRows)
private def box36647_12_gram562_run0 : Option (Grid 11) := box36647_12_gram562_run0Rows.map Grid.ofRows
private theorem box36647_12_gram562_run0_eq : (box36647_12_gram561_left.bind (run row36647Orientation.signs 7 0x8230429785a67496746586946194)) = box36647_12_gram562_run0 := by decide +kernel

private theorem box36647_12_gram562_run : box36647_12_gram561_left.bind (run row36647Orientation.signs 7 0x8230429785a67496746586946194) = box36647_12_gram562_run0 :=
  box36647_12_gram562_run0_eq

private def box36647_12_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram562_run0 0 0 5 6 (187378836967208) false).map Grid.toRows)
private def box36647_12_gram562_left : Option (Grid 11) := box36647_12_gram562_leftRows.map Grid.ofRows
private theorem box36647_12_gram562_left_eq : splitChild? row36647Orientation.signs box36647_12_gram562_run0 0 0 5 6 (187378836967208) false = box36647_12_gram562_left := by decide +kernel

private def box36647_12_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram562_run0 0 0 5 6 (187378836967208) true).map Grid.toRows)
private def box36647_12_gram562_right : Option (Grid 11) := box36647_12_gram562_rightRows.map Grid.ofRows
private theorem box36647_12_gram562_right_eq : splitChild? row36647Orientation.signs box36647_12_gram562_run0 0 0 5 6 (187378836967208) true = box36647_12_gram562_right := by decide +kernel

private def box36647_12_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram562_left.bind (run row36647Orientation.signs 8 0x85a6427676a521a5a175a75282a6a765a2657165))).map Grid.toRows)
private def box36647_12_gram563_run0 : Option (Grid 11) := box36647_12_gram563_run0Rows.map Grid.ofRows
private theorem box36647_12_gram563_run0_eq : (box36647_12_gram562_left.bind (run row36647Orientation.signs 8 0x85a6427676a521a5a175a75282a6a765a2657165)) = box36647_12_gram563_run0 := by decide +kernel

private def box36647_12_gram563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram563_run0.bind (run row36647Orientation.signs 2 0x85a64276))).map Grid.toRows)
private def box36647_12_gram563_run8 : Option (Grid 11) := box36647_12_gram563_run8Rows.map Grid.ofRows
private theorem box36647_12_gram563_run8_eq : (box36647_12_gram563_run0.bind (run row36647Orientation.signs 2 0x85a64276)) = box36647_12_gram563_run8 := by decide +kernel

private theorem box36647_12_gram563_run : box36647_12_gram562_left.bind (run row36647Orientation.signs 10 0x85a6427676a521a5a175a75282a6a765a2657165) = box36647_12_gram563_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x85a6427676a521a5a175a75282a6a765a2657165 box36647_12_gram563_run0_eq (box36647_12_gram563_run8_eq)

private def box36647_12_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram563_run8 0 0 4 5 (13398837472052) false).map Grid.toRows)
private def box36647_12_gram563_left : Option (Grid 11) := box36647_12_gram563_leftRows.map Grid.ofRows
private theorem box36647_12_gram563_left_eq : splitChild? row36647Orientation.signs box36647_12_gram563_run8 0 0 4 5 (13398837472052) false = box36647_12_gram563_left := by decide +kernel

private def box36647_12_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram563_run8 0 0 4 5 (13398837472052) true).map Grid.toRows)
private def box36647_12_gram563_right : Option (Grid 11) := box36647_12_gram563_rightRows.map Grid.ofRows
private theorem box36647_12_gram563_right_eq : splitChild? row36647Orientation.signs box36647_12_gram563_run8 0 0 4 5 (13398837472052) true = box36647_12_gram563_right := by decide +kernel

private def box36647_12_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram563_left.bind (run row36647Orientation.signs 8 0x6372506280959854905460524051904185a686a57165619495649154a06250626052a4515041))).map Grid.toRows)
private def box36647_12_gram564_run0 : Option (Grid 11) := box36647_12_gram564_run0Rows.map Grid.ofRows
private theorem box36647_12_gram564_run0_eq : (box36647_12_gram563_left.bind (run row36647Orientation.signs 8 0x6372506280959854905460524051904185a686a57165619495649154a06250626052a4515041)) = box36647_12_gram564_run0 := by decide +kernel

private def box36647_12_gram564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram564_run0.bind (run row36647Orientation.signs 8 0x6372506280959854905460524051904185a686a57165))).map Grid.toRows)
private def box36647_12_gram564_run8 : Option (Grid 11) := box36647_12_gram564_run8Rows.map Grid.ofRows
private theorem box36647_12_gram564_run8_eq : (box36647_12_gram564_run0.bind (run row36647Orientation.signs 8 0x6372506280959854905460524051904185a686a57165)) = box36647_12_gram564_run8 := by decide +kernel

private def box36647_12_gram564_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram564_run8.bind (run row36647Orientation.signs 3 0x637250628095))).map Grid.toRows)
private def box36647_12_gram564_run16 : Option (Grid 11) := box36647_12_gram564_run16Rows.map Grid.ofRows
private theorem box36647_12_gram564_run16_eq : (box36647_12_gram564_run8.bind (run row36647Orientation.signs 3 0x637250628095)) = box36647_12_gram564_run16 := by decide +kernel

private theorem box36647_12_gram564_run : box36647_12_gram563_left.bind (run row36647Orientation.signs 19 0x6372506280959854905460524051904185a686a57165619495649154a06250626052a4515041) = box36647_12_gram564_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x6372506280959854905460524051904185a686a57165619495649154a06250626052a4515041 box36647_12_gram564_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x6372506280959854905460524051904185a686a57165 box36647_12_gram564_run8_eq (box36647_12_gram564_run16_eq))

private def box36647_12_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram564_run16 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram564_left : Option (Grid 11) := box36647_12_gram564_leftRows.map Grid.ofRows
private theorem box36647_12_gram564_left_eq : splitChild? row36647Orientation.signs box36647_12_gram564_run16 0 0 4 6 (-187378836967209) false = box36647_12_gram564_left := by decide +kernel

private def box36647_12_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram564_run16 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram564_right : Option (Grid 11) := box36647_12_gram564_rightRows.map Grid.ofRows
private theorem box36647_12_gram564_right_eq : splitChild? row36647Orientation.signs box36647_12_gram564_run16 0 0 4 6 (-187378836967209) true = box36647_12_gram564_right := by decide +kernel

private def box36647_12_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram564_left.bind (run row36647Orientation.signs 8 0xa98282308095985432a182a985a692a631766175716586946194a964))).map Grid.toRows)
private def box36647_12_gram565_run0 : Option (Grid 11) := box36647_12_gram565_run0Rows.map Grid.ofRows
private theorem box36647_12_gram565_run0_eq : (box36647_12_gram564_left.bind (run row36647Orientation.signs 8 0xa98282308095985432a182a985a692a631766175716586946194a964)) = box36647_12_gram565_run0 := by decide +kernel

private def box36647_12_gram565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram565_run0.bind (run row36647Orientation.signs 6 0xa98282308095985432a182a9))).map Grid.toRows)
private def box36647_12_gram565_run8 : Option (Grid 11) := box36647_12_gram565_run8Rows.map Grid.ofRows
private theorem box36647_12_gram565_run8_eq : (box36647_12_gram565_run0.bind (run row36647Orientation.signs 6 0xa98282308095985432a182a9)) = box36647_12_gram565_run8 := by decide +kernel

private theorem box36647_12_gram565_run : box36647_12_gram564_left.bind (run row36647Orientation.signs 14 0xa98282308095985432a182a985a692a631766175716586946194a964) = box36647_12_gram565_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0xa98282308095985432a182a985a692a631766175716586946194a964 box36647_12_gram565_run0_eq (box36647_12_gram565_run8_eq)

def box36647_12_gram565 : Tree 11 := .close 14 0xa98282308095985432a182a985a692a631766175716586946194a964
private theorem box36647_12_gram565_checked : box36647_12_gram565.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram564_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram565_run (by decide +kernel)

private def box36647_12_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram564_right.bind (run row36647Orientation.signs 8 0x762172a021a0a720a098809598549054a083a07250626052a3427061904185a943a86194a96491548054a32185a93176a46542656194a9649564))).map Grid.toRows)
private def box36647_12_gram566_run0 : Option (Grid 11) := box36647_12_gram566_run0Rows.map Grid.ofRows
private theorem box36647_12_gram566_run0_eq : (box36647_12_gram564_right.bind (run row36647Orientation.signs 8 0x762172a021a0a720a098809598549054a083a07250626052a3427061904185a943a86194a96491548054a32185a93176a46542656194a9649564)) = box36647_12_gram566_run0 := by decide +kernel

private def box36647_12_gram566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram566_run0.bind (run row36647Orientation.signs 8 0x762172a021a0a720a098809598549054a083a07250626052a3427061904185a943a86194a96491548054))).map Grid.toRows)
private def box36647_12_gram566_run8 : Option (Grid 11) := box36647_12_gram566_run8Rows.map Grid.ofRows
private theorem box36647_12_gram566_run8_eq : (box36647_12_gram566_run0.bind (run row36647Orientation.signs 8 0x762172a021a0a720a098809598549054a083a07250626052a3427061904185a943a86194a96491548054)) = box36647_12_gram566_run8 := by decide +kernel

private def box36647_12_gram566_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram566_run8.bind (run row36647Orientation.signs 8 0x762172a021a0a720a098809598549054a083a07250626052a342))).map Grid.toRows)
private def box36647_12_gram566_run16 : Option (Grid 11) := box36647_12_gram566_run16Rows.map Grid.ofRows
private theorem box36647_12_gram566_run16_eq : (box36647_12_gram566_run8.bind (run row36647Orientation.signs 8 0x762172a021a0a720a098809598549054a083a07250626052a342)) = box36647_12_gram566_run16 := by decide +kernel

private def box36647_12_gram566_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram566_run16.bind (run row36647Orientation.signs 5 0x762172a021a0a720a098))).map Grid.toRows)
private def box36647_12_gram566_run24 : Option (Grid 11) := box36647_12_gram566_run24Rows.map Grid.ofRows
private theorem box36647_12_gram566_run24_eq : (box36647_12_gram566_run16.bind (run row36647Orientation.signs 5 0x762172a021a0a720a098)) = box36647_12_gram566_run24 := by decide +kernel

private theorem box36647_12_gram566_run : box36647_12_gram564_right.bind (run row36647Orientation.signs 29 0x762172a021a0a720a098809598549054a083a07250626052a3427061904185a943a86194a96491548054a32185a93176a46542656194a9649564) = box36647_12_gram566_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x762172a021a0a720a098809598549054a083a07250626052a3427061904185a943a86194a96491548054a32185a93176a46542656194a9649564 box36647_12_gram566_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x762172a021a0a720a098809598549054a083a07250626052a3427061904185a943a86194a96491548054 box36647_12_gram566_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x762172a021a0a720a098809598549054a083a07250626052a342 box36647_12_gram566_run16_eq (box36647_12_gram566_run24_eq)))

def box36647_12_gram566 : Tree 11 := .close 29 0x762172a021a0a720a098809598549054a083a07250626052a3427061904185a943a86194a96491548054a32185a93176a46542656194a9649564
private theorem box36647_12_gram566_checked : box36647_12_gram566.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram564_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram566_run (by decide +kernel)

def box36647_12_gram564 : Tree 11 := .split 19 0x6372506280959854905460524051904185a686a57165619495649154a06250626052a4515041 4 6 (-187378836967209) box36647_12_gram565 box36647_12_gram566
private theorem box36647_12_gram564_checked : box36647_12_gram564.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram563_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram564_run box36647_12_gram564_left_eq box36647_12_gram564_right_eq box36647_12_gram565_checked box36647_12_gram566_checked

private def box36647_12_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram563_right.bind (run row36647Orientation.signs 7 0x985491549041a475956481544251))).map Grid.toRows)
private def box36647_12_gram567_run0 : Option (Grid 11) := box36647_12_gram567_run0Rows.map Grid.ofRows
private theorem box36647_12_gram567_run0_eq : (box36647_12_gram563_right.bind (run row36647Orientation.signs 7 0x985491549041a475956481544251)) = box36647_12_gram567_run0 := by decide +kernel

private theorem box36647_12_gram567_run : box36647_12_gram563_right.bind (run row36647Orientation.signs 7 0x985491549041a475956481544251) = box36647_12_gram567_run0 :=
  box36647_12_gram567_run0_eq

private def box36647_12_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram567_run0 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram567_left : Option (Grid 11) := box36647_12_gram567_leftRows.map Grid.ofRows
private theorem box36647_12_gram567_left_eq : splitChild? row36647Orientation.signs box36647_12_gram567_run0 0 0 4 6 (-187378836967209) false = box36647_12_gram567_left := by decide +kernel

private def box36647_12_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram567_run0 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram567_right : Option (Grid 11) := box36647_12_gram567_rightRows.map Grid.ofRows
private theorem box36647_12_gram567_right_eq : splitChild? row36647Orientation.signs box36647_12_gram567_run0 0 0 4 6 (-187378836967209) true = box36647_12_gram567_right := by decide +kernel

private def box36647_12_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram567_left.bind (run row36647Orientation.signs 8 0xa982823082a992768095985432a1a961905185a9317671656194a96495646354))).map Grid.toRows)
private def box36647_12_gram568_run0 : Option (Grid 11) := box36647_12_gram568_run0Rows.map Grid.ofRows
private theorem box36647_12_gram568_run0_eq : (box36647_12_gram567_left.bind (run row36647Orientation.signs 8 0xa982823082a992768095985432a1a961905185a9317671656194a96495646354)) = box36647_12_gram568_run0 := by decide +kernel

private def box36647_12_gram568_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram568_run0.bind (run row36647Orientation.signs 8 0xa982823082a992768095985432a1a961))).map Grid.toRows)
private def box36647_12_gram568_run8 : Option (Grid 11) := box36647_12_gram568_run8Rows.map Grid.ofRows
private theorem box36647_12_gram568_run8_eq : (box36647_12_gram568_run0.bind (run row36647Orientation.signs 8 0xa982823082a992768095985432a1a961)) = box36647_12_gram568_run8 := by decide +kernel

private theorem box36647_12_gram568_run : box36647_12_gram567_left.bind (run row36647Orientation.signs 16 0xa982823082a992768095985432a1a961905185a9317671656194a96495646354) = box36647_12_gram568_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0xa982823082a992768095985432a1a961905185a9317671656194a96495646354 box36647_12_gram568_run0_eq (box36647_12_gram568_run8_eq)

def box36647_12_gram568 : Tree 11 := .close 16 0xa982823082a992768095985432a1a961905185a9317671656194a96495646354
private theorem box36647_12_gram568_checked : box36647_12_gram568.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram567_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram568_run (by decide +kernel)

private def box36647_12_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram567_right.bind (run row36647Orientation.signs 8 0x40a8a065a0845084805460525042408140518541812082a94296819580959854925450626052905185a9429650626052a96150616194925491542176a4656194a9649564))).map Grid.toRows)
private def box36647_12_gram569_run0 : Option (Grid 11) := box36647_12_gram569_run0Rows.map Grid.ofRows
private theorem box36647_12_gram569_run0_eq : (box36647_12_gram567_right.bind (run row36647Orientation.signs 8 0x40a8a065a0845084805460525042408140518541812082a94296819580959854925450626052905185a9429650626052a96150616194925491542176a4656194a9649564)) = box36647_12_gram569_run0 := by decide +kernel

private def box36647_12_gram569_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram569_run0.bind (run row36647Orientation.signs 8 0x40a8a065a0845084805460525042408140518541812082a94296819580959854925450626052905185a9429650626052a9615061))).map Grid.toRows)
private def box36647_12_gram569_run8 : Option (Grid 11) := box36647_12_gram569_run8Rows.map Grid.ofRows
private theorem box36647_12_gram569_run8_eq : (box36647_12_gram569_run0.bind (run row36647Orientation.signs 8 0x40a8a065a0845084805460525042408140518541812082a94296819580959854925450626052905185a9429650626052a9615061)) = box36647_12_gram569_run8 := by decide +kernel

private def box36647_12_gram569_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram569_run8.bind (run row36647Orientation.signs 8 0x40a8a065a0845084805460525042408140518541812082a9429681958095985492545062))).map Grid.toRows)
private def box36647_12_gram569_run16 : Option (Grid 11) := box36647_12_gram569_run16Rows.map Grid.ofRows
private theorem box36647_12_gram569_run16_eq : (box36647_12_gram569_run8.bind (run row36647Orientation.signs 8 0x40a8a065a0845084805460525042408140518541812082a9429681958095985492545062)) = box36647_12_gram569_run16 := by decide +kernel

private def box36647_12_gram569_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram569_run16.bind (run row36647Orientation.signs 8 0x40a8a065a0845084805460525042408140518541))).map Grid.toRows)
private def box36647_12_gram569_run24 : Option (Grid 11) := box36647_12_gram569_run24Rows.map Grid.ofRows
private theorem box36647_12_gram569_run24_eq : (box36647_12_gram569_run16.bind (run row36647Orientation.signs 8 0x40a8a065a0845084805460525042408140518541)) = box36647_12_gram569_run24 := by decide +kernel

private def box36647_12_gram569_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram569_run24.bind (run row36647Orientation.signs 2 0x40a8a065))).map Grid.toRows)
private def box36647_12_gram569_run32 : Option (Grid 11) := box36647_12_gram569_run32Rows.map Grid.ofRows
private theorem box36647_12_gram569_run32_eq : (box36647_12_gram569_run24.bind (run row36647Orientation.signs 2 0x40a8a065)) = box36647_12_gram569_run32 := by decide +kernel

private theorem box36647_12_gram569_run : box36647_12_gram567_right.bind (run row36647Orientation.signs 34 0x40a8a065a0845084805460525042408140518541812082a94296819580959854925450626052905185a9429650626052a96150616194925491542176a4656194a9649564) = box36647_12_gram569_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x40a8a065a0845084805460525042408140518541812082a94296819580959854925450626052905185a9429650626052a96150616194925491542176a4656194a9649564 box36647_12_gram569_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x40a8a065a0845084805460525042408140518541812082a94296819580959854925450626052905185a9429650626052a9615061 box36647_12_gram569_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x40a8a065a0845084805460525042408140518541812082a9429681958095985492545062 box36647_12_gram569_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x40a8a065a0845084805460525042408140518541 box36647_12_gram569_run24_eq (box36647_12_gram569_run32_eq))))

def box36647_12_gram569 : Tree 11 := .close 34 0x40a8a065a0845084805460525042408140518541812082a94296819580959854925450626052905185a9429650626052a96150616194925491542176a4656194a9649564
private theorem box36647_12_gram569_checked : box36647_12_gram569.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram567_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram569_run (by decide +kernel)

def box36647_12_gram567 : Tree 11 := .split 7 0x985491549041a475956481544251 4 6 (-187378836967209) box36647_12_gram568 box36647_12_gram569
private theorem box36647_12_gram567_checked : box36647_12_gram567.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram563_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram567_run box36647_12_gram567_left_eq box36647_12_gram567_right_eq box36647_12_gram568_checked box36647_12_gram569_checked

def box36647_12_gram563 : Tree 11 := .split 10 0x85a6427676a521a5a175a75282a6a765a2657165 4 5 (13398837472052) box36647_12_gram564 box36647_12_gram567
private theorem box36647_12_gram563_checked : box36647_12_gram563.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram562_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram563_run box36647_12_gram563_left_eq box36647_12_gram563_right_eq box36647_12_gram564_checked box36647_12_gram567_checked

private def box36647_12_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram562_right.bind (run row36647Orientation.signs 8 0x914090a840a880a7807686a5a96498549054a0838073a472a372a07290726072a0625062a7526052874232a150617041a321327085a67496957642763176217686a576a582a572a56175a7657465a265426571656354))).map Grid.toRows)
private def box36647_12_gram570_run0 : Option (Grid 11) := box36647_12_gram570_run0Rows.map Grid.ofRows
private theorem box36647_12_gram570_run0_eq : (box36647_12_gram562_right.bind (run row36647Orientation.signs 8 0x914090a840a880a7807686a5a96498549054a0838073a472a372a07290726072a0625062a7526052874232a150617041a321327085a67496957642763176217686a576a582a572a56175a7657465a265426571656354)) = box36647_12_gram570_run0 := by decide +kernel

private def box36647_12_gram570_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram570_run0.bind (run row36647Orientation.signs 8 0x914090a840a880a7807686a5a96498549054a0838073a472a372a07290726072a0625062a7526052874232a150617041a321327085a67496957642763176217686a576a582a5))).map Grid.toRows)
private def box36647_12_gram570_run8 : Option (Grid 11) := box36647_12_gram570_run8Rows.map Grid.ofRows
private theorem box36647_12_gram570_run8_eq : (box36647_12_gram570_run0.bind (run row36647Orientation.signs 8 0x914090a840a880a7807686a5a96498549054a0838073a472a372a07290726072a0625062a7526052874232a150617041a321327085a67496957642763176217686a576a582a5)) = box36647_12_gram570_run8 := by decide +kernel

private def box36647_12_gram570_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram570_run8.bind (run row36647Orientation.signs 8 0x914090a840a880a7807686a5a96498549054a0838073a472a372a07290726072a0625062a7526052874232a150617041a321327085a6))).map Grid.toRows)
private def box36647_12_gram570_run16 : Option (Grid 11) := box36647_12_gram570_run16Rows.map Grid.ofRows
private theorem box36647_12_gram570_run16_eq : (box36647_12_gram570_run8.bind (run row36647Orientation.signs 8 0x914090a840a880a7807686a5a96498549054a0838073a472a372a07290726072a0625062a7526052874232a150617041a321327085a6)) = box36647_12_gram570_run16 := by decide +kernel

private def box36647_12_gram570_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram570_run16.bind (run row36647Orientation.signs 8 0x914090a840a880a7807686a5a96498549054a0838073a472a372a07290726072a0625062a752))).map Grid.toRows)
private def box36647_12_gram570_run24 : Option (Grid 11) := box36647_12_gram570_run24Rows.map Grid.ofRows
private theorem box36647_12_gram570_run24_eq : (box36647_12_gram570_run16.bind (run row36647Orientation.signs 8 0x914090a840a880a7807686a5a96498549054a0838073a472a372a07290726072a0625062a752)) = box36647_12_gram570_run24 := by decide +kernel

private def box36647_12_gram570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram570_run24.bind (run row36647Orientation.signs 8 0x914090a840a880a7807686a5a96498549054a0838073))).map Grid.toRows)
private def box36647_12_gram570_run32 : Option (Grid 11) := box36647_12_gram570_run32Rows.map Grid.ofRows
private theorem box36647_12_gram570_run32_eq : (box36647_12_gram570_run24.bind (run row36647Orientation.signs 8 0x914090a840a880a7807686a5a96498549054a0838073)) = box36647_12_gram570_run32 := by decide +kernel

private def box36647_12_gram570_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram570_run32.bind (run row36647Orientation.signs 3 0x914090a840a8))).map Grid.toRows)
private def box36647_12_gram570_run40 : Option (Grid 11) := box36647_12_gram570_run40Rows.map Grid.ofRows
private theorem box36647_12_gram570_run40_eq : (box36647_12_gram570_run32.bind (run row36647Orientation.signs 3 0x914090a840a8)) = box36647_12_gram570_run40 := by decide +kernel

private theorem box36647_12_gram570_run : box36647_12_gram562_right.bind (run row36647Orientation.signs 43 0x914090a840a880a7807686a5a96498549054a0838073a472a372a07290726072a0625062a7526052874232a150617041a321327085a67496957642763176217686a576a582a572a56175a7657465a265426571656354) = box36647_12_gram570_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x914090a840a880a7807686a5a96498549054a0838073a472a372a07290726072a0625062a7526052874232a150617041a321327085a67496957642763176217686a576a582a572a56175a7657465a265426571656354 box36647_12_gram570_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x914090a840a880a7807686a5a96498549054a0838073a472a372a07290726072a0625062a7526052874232a150617041a321327085a67496957642763176217686a576a582a5 box36647_12_gram570_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x914090a840a880a7807686a5a96498549054a0838073a472a372a07290726072a0625062a7526052874232a150617041a321327085a6 box36647_12_gram570_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x914090a840a880a7807686a5a96498549054a0838073a472a372a07290726072a0625062a752 box36647_12_gram570_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x914090a840a880a7807686a5a96498549054a0838073 box36647_12_gram570_run32_eq (box36647_12_gram570_run40_eq)))))

def box36647_12_gram570 : Tree 11 := .close 43 0x914090a840a880a7807686a5a96498549054a0838073a472a372a07290726072a0625062a7526052874232a150617041a321327085a67496957642763176217686a576a582a572a56175a7657465a265426571656354
private theorem box36647_12_gram570_checked : box36647_12_gram570.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram562_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram570_run (by decide +kernel)

def box36647_12_gram562 : Tree 11 := .split 7 0x8230429785a67496746586946194 5 6 (187378836967208) box36647_12_gram563 box36647_12_gram570
private theorem box36647_12_gram562_checked : box36647_12_gram562.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram561_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram562_run box36647_12_gram562_left_eq box36647_12_gram562_right_eq box36647_12_gram563_checked box36647_12_gram570_checked

private def box36647_12_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram561_right.bind (run row36647Orientation.signs 3 0x427674964296))).map Grid.toRows)
private def box36647_12_gram571_run0 : Option (Grid 11) := box36647_12_gram571_run0Rows.map Grid.ofRows
private theorem box36647_12_gram571_run0_eq : (box36647_12_gram561_right.bind (run row36647Orientation.signs 3 0x427674964296)) = box36647_12_gram571_run0 := by decide +kernel

private theorem box36647_12_gram571_run : box36647_12_gram561_right.bind (run row36647Orientation.signs 3 0x427674964296) = box36647_12_gram571_run0 :=
  box36647_12_gram571_run0_eq

private def box36647_12_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram571_run0 0 0 5 6 (187378836967208) false).map Grid.toRows)
private def box36647_12_gram571_left : Option (Grid 11) := box36647_12_gram571_leftRows.map Grid.ofRows
private theorem box36647_12_gram571_left_eq : splitChild? row36647Orientation.signs box36647_12_gram571_run0 0 0 5 6 (187378836967208) false = box36647_12_gram571_left := by decide +kernel

private def box36647_12_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram571_run0 0 0 5 6 (187378836967208) true).map Grid.toRows)
private def box36647_12_gram571_right : Option (Grid 11) := box36647_12_gram571_rightRows.map Grid.ofRows
private theorem box36647_12_gram571_right_eq : splitChild? row36647Orientation.signs box36647_12_gram571_run0 0 0 5 6 (187378836967208) true = box36647_12_gram571_right := by decide +kernel

private def box36647_12_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram571_left.bind (run row36647Orientation.signs 4 0x76a5a75282a6a265))).map Grid.toRows)
private def box36647_12_gram572_run0 : Option (Grid 11) := box36647_12_gram572_run0Rows.map Grid.ofRows
private theorem box36647_12_gram572_run0_eq : (box36647_12_gram571_left.bind (run row36647Orientation.signs 4 0x76a5a75282a6a265)) = box36647_12_gram572_run0 := by decide +kernel

private theorem box36647_12_gram572_run : box36647_12_gram571_left.bind (run row36647Orientation.signs 4 0x76a5a75282a6a265) = box36647_12_gram572_run0 :=
  box36647_12_gram572_run0_eq

private def box36647_12_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram572_run0 0 0 4 5 (13398837472052) false).map Grid.toRows)
private def box36647_12_gram572_left : Option (Grid 11) := box36647_12_gram572_leftRows.map Grid.ofRows
private theorem box36647_12_gram572_left_eq : splitChild? row36647Orientation.signs box36647_12_gram572_run0 0 0 4 5 (13398837472052) false = box36647_12_gram572_left := by decide +kernel

private def box36647_12_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram572_run0 0 0 4 5 (13398837472052) true).map Grid.toRows)
private def box36647_12_gram572_right : Option (Grid 11) := box36647_12_gram572_rightRows.map Grid.ofRows
private theorem box36647_12_gram572_right_eq : splitChild? row36647Orientation.signs box36647_12_gram572_run0 0 0 4 5 (13398837472052) true = box36647_12_gram572_right := by decide +kernel

private def box36647_12_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram572_left.bind (run row36647Orientation.signs 8 0x86a460524051904143a8a465506260525041))).map Grid.toRows)
private def box36647_12_gram573_run0 : Option (Grid 11) := box36647_12_gram573_run0Rows.map Grid.ofRows
private theorem box36647_12_gram573_run0_eq : (box36647_12_gram572_left.bind (run row36647Orientation.signs 8 0x86a460524051904143a8a465506260525041)) = box36647_12_gram573_run0 := by decide +kernel

private def box36647_12_gram573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram573_run0.bind (run row36647Orientation.signs 1 0x86a4))).map Grid.toRows)
private def box36647_12_gram573_run8 : Option (Grid 11) := box36647_12_gram573_run8Rows.map Grid.ofRows
private theorem box36647_12_gram573_run8_eq : (box36647_12_gram573_run0.bind (run row36647Orientation.signs 1 0x86a4)) = box36647_12_gram573_run8 := by decide +kernel

private theorem box36647_12_gram573_run : box36647_12_gram572_left.bind (run row36647Orientation.signs 9 0x86a460524051904143a8a465506260525041) = box36647_12_gram573_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x86a460524051904143a8a465506260525041 box36647_12_gram573_run0_eq (box36647_12_gram573_run8_eq)

private def box36647_12_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram573_run8 0 0 4 6 (-162524551325044) false).map Grid.toRows)
private def box36647_12_gram573_left : Option (Grid 11) := box36647_12_gram573_leftRows.map Grid.ofRows
private theorem box36647_12_gram573_left_eq : splitChild? row36647Orientation.signs box36647_12_gram573_run8 0 0 4 6 (-162524551325044) false = box36647_12_gram573_left := by decide +kernel

private def box36647_12_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram573_run8 0 0 4 6 (-162524551325044) true).map Grid.toRows)
private def box36647_12_gram573_right : Option (Grid 11) := box36647_12_gram573_rightRows.map Grid.ofRows
private theorem box36647_12_gram573_right_eq : splitChild? row36647Orientation.signs box36647_12_gram573_run8 0 0 4 6 (-162524551325044) true = box36647_12_gram573_right := by decide +kernel

private def box36647_12_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram573_left.bind (run row36647Orientation.signs 8 0xa482823032a131606384315443826372821082a9985486548154805485a9217680956194a964985491547154905485a6a465426586949564))).map Grid.toRows)
private def box36647_12_gram574_run0 : Option (Grid 11) := box36647_12_gram574_run0Rows.map Grid.ofRows
private theorem box36647_12_gram574_run0_eq : (box36647_12_gram573_left.bind (run row36647Orientation.signs 8 0xa482823032a131606384315443826372821082a9985486548154805485a9217680956194a964985491547154905485a6a465426586949564)) = box36647_12_gram574_run0 := by decide +kernel

private def box36647_12_gram574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram574_run0.bind (run row36647Orientation.signs 8 0xa482823032a131606384315443826372821082a9985486548154805485a9217680956194a9649854))).map Grid.toRows)
private def box36647_12_gram574_run8 : Option (Grid 11) := box36647_12_gram574_run8Rows.map Grid.ofRows
private theorem box36647_12_gram574_run8_eq : (box36647_12_gram574_run0.bind (run row36647Orientation.signs 8 0xa482823032a131606384315443826372821082a9985486548154805485a9217680956194a9649854)) = box36647_12_gram574_run8 := by decide +kernel

private def box36647_12_gram574_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram574_run8.bind (run row36647Orientation.signs 8 0xa482823032a131606384315443826372821082a998548654))).map Grid.toRows)
private def box36647_12_gram574_run16 : Option (Grid 11) := box36647_12_gram574_run16Rows.map Grid.ofRows
private theorem box36647_12_gram574_run16_eq : (box36647_12_gram574_run8.bind (run row36647Orientation.signs 8 0xa482823032a131606384315443826372821082a998548654)) = box36647_12_gram574_run16 := by decide +kernel

private def box36647_12_gram574_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram574_run16.bind (run row36647Orientation.signs 4 0xa482823032a13160))).map Grid.toRows)
private def box36647_12_gram574_run24 : Option (Grid 11) := box36647_12_gram574_run24Rows.map Grid.ofRows
private theorem box36647_12_gram574_run24_eq : (box36647_12_gram574_run16.bind (run row36647Orientation.signs 4 0xa482823032a13160)) = box36647_12_gram574_run24 := by decide +kernel

private theorem box36647_12_gram574_run : box36647_12_gram573_left.bind (run row36647Orientation.signs 28 0xa482823032a131606384315443826372821082a9985486548154805485a9217680956194a964985491547154905485a6a465426586949564) = box36647_12_gram574_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0xa482823032a131606384315443826372821082a9985486548154805485a9217680956194a964985491547154905485a6a465426586949564 box36647_12_gram574_run0_eq (run_from_eq row36647Orientation.signs 8 12 0xa482823032a131606384315443826372821082a9985486548154805485a9217680956194a9649854 box36647_12_gram574_run8_eq (run_from_eq row36647Orientation.signs 8 4 0xa482823032a131606384315443826372821082a998548654 box36647_12_gram574_run16_eq (box36647_12_gram574_run24_eq)))

def box36647_12_gram574 : Tree 11 := .close 28 0xa482823032a131606384315443826372821082a9985486548154805485a9217680956194a964985491547154905485a6a465426586949564
private theorem box36647_12_gram574_checked : box36647_12_gram574.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram573_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram574_run (by decide +kernel)

private def box36647_12_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram573_right.bind (run row36647Orientation.signs 8 0xa482823042108054214332a13160638443a8a3213160317663846372806586a461949154715485a982a985a67495a465426586a4a96498649564))).map Grid.toRows)
private def box36647_12_gram575_run0 : Option (Grid 11) := box36647_12_gram575_run0Rows.map Grid.ofRows
private theorem box36647_12_gram575_run0_eq : (box36647_12_gram573_right.bind (run row36647Orientation.signs 8 0xa482823042108054214332a13160638443a8a3213160317663846372806586a461949154715485a982a985a67495a465426586a4a96498649564)) = box36647_12_gram575_run0 := by decide +kernel

private def box36647_12_gram575_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram575_run0.bind (run row36647Orientation.signs 8 0xa482823042108054214332a13160638443a8a3213160317663846372806586a461949154715485a982a9))).map Grid.toRows)
private def box36647_12_gram575_run8 : Option (Grid 11) := box36647_12_gram575_run8Rows.map Grid.ofRows
private theorem box36647_12_gram575_run8_eq : (box36647_12_gram575_run0.bind (run row36647Orientation.signs 8 0xa482823042108054214332a13160638443a8a3213160317663846372806586a461949154715485a982a9)) = box36647_12_gram575_run8 := by decide +kernel

private def box36647_12_gram575_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram575_run8.bind (run row36647Orientation.signs 8 0xa482823042108054214332a13160638443a8a321316031766384))).map Grid.toRows)
private def box36647_12_gram575_run16 : Option (Grid 11) := box36647_12_gram575_run16Rows.map Grid.ofRows
private theorem box36647_12_gram575_run16_eq : (box36647_12_gram575_run8.bind (run row36647Orientation.signs 8 0xa482823042108054214332a13160638443a8a321316031766384)) = box36647_12_gram575_run16 := by decide +kernel

private def box36647_12_gram575_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram575_run16.bind (run row36647Orientation.signs 5 0xa4828230421080542143))).map Grid.toRows)
private def box36647_12_gram575_run24 : Option (Grid 11) := box36647_12_gram575_run24Rows.map Grid.ofRows
private theorem box36647_12_gram575_run24_eq : (box36647_12_gram575_run16.bind (run row36647Orientation.signs 5 0xa4828230421080542143)) = box36647_12_gram575_run24 := by decide +kernel

private theorem box36647_12_gram575_run : box36647_12_gram573_right.bind (run row36647Orientation.signs 29 0xa482823042108054214332a13160638443a8a3213160317663846372806586a461949154715485a982a985a67495a465426586a4a96498649564) = box36647_12_gram575_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0xa482823042108054214332a13160638443a8a3213160317663846372806586a461949154715485a982a985a67495a465426586a4a96498649564 box36647_12_gram575_run0_eq (run_from_eq row36647Orientation.signs 8 13 0xa482823042108054214332a13160638443a8a3213160317663846372806586a461949154715485a982a9 box36647_12_gram575_run8_eq (run_from_eq row36647Orientation.signs 8 5 0xa482823042108054214332a13160638443a8a321316031766384 box36647_12_gram575_run16_eq (box36647_12_gram575_run24_eq)))

def box36647_12_gram575 : Tree 11 := .close 29 0xa482823042108054214332a13160638443a8a3213160317663846372806586a461949154715485a982a985a67495a465426586a4a96498649564
private theorem box36647_12_gram575_checked : box36647_12_gram575.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram573_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram575_run (by decide +kernel)

def box36647_12_gram573 : Tree 11 := .split 9 0x86a460524051904143a8a465506260525041 4 6 (-162524551325044) box36647_12_gram574 box36647_12_gram575
private theorem box36647_12_gram573_checked : box36647_12_gram573.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram572_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram573_run box36647_12_gram573_left_eq box36647_12_gram573_right_eq box36647_12_gram574_checked box36647_12_gram575_checked

private def box36647_12_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram572_right.bind (run row36647Orientation.signs 4 0x91549564a0624251))).map Grid.toRows)
private def box36647_12_gram576_run0 : Option (Grid 11) := box36647_12_gram576_run0Rows.map Grid.ofRows
private theorem box36647_12_gram576_run0_eq : (box36647_12_gram572_right.bind (run row36647Orientation.signs 4 0x91549564a0624251)) = box36647_12_gram576_run0 := by decide +kernel

private theorem box36647_12_gram576_run : box36647_12_gram572_right.bind (run row36647Orientation.signs 4 0x91549564a0624251) = box36647_12_gram576_run0 :=
  box36647_12_gram576_run0_eq

private def box36647_12_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram576_run0 0 0 4 6 (-162524551325044) false).map Grid.toRows)
private def box36647_12_gram576_left : Option (Grid 11) := box36647_12_gram576_leftRows.map Grid.ofRows
private theorem box36647_12_gram576_left_eq : splitChild? row36647Orientation.signs box36647_12_gram576_run0 0 0 4 6 (-162524551325044) false = box36647_12_gram576_left := by decide +kernel

private def box36647_12_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram576_run0 0 0 4 6 (-162524551325044) true).map Grid.toRows)
private def box36647_12_gram576_right : Option (Grid 11) := box36647_12_gram576_rightRows.map Grid.ofRows
private theorem box36647_12_gram576_right_eq : splitChild? row36647Orientation.signs box36647_12_gram576_run0 0 0 4 6 (-162524551325044) true = box36647_12_gram576_right := by decide +kernel

private def box36647_12_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram576_left.bind (run row36647Orientation.signs 8 0x42969254637285a9429621656194a9649254915485a62176a46574658694619498649564))).map Grid.toRows)
private def box36647_12_gram577_run0 : Option (Grid 11) := box36647_12_gram577_run0Rows.map Grid.ofRows
private theorem box36647_12_gram577_run0_eq : (box36647_12_gram576_left.bind (run row36647Orientation.signs 8 0x42969254637285a9429621656194a9649254915485a62176a46574658694619498649564)) = box36647_12_gram577_run0 := by decide +kernel

private def box36647_12_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram577_run0.bind (run row36647Orientation.signs 8 0x42969254637285a9429621656194a96492549154))).map Grid.toRows)
private def box36647_12_gram577_run8 : Option (Grid 11) := box36647_12_gram577_run8Rows.map Grid.ofRows
private theorem box36647_12_gram577_run8_eq : (box36647_12_gram577_run0.bind (run row36647Orientation.signs 8 0x42969254637285a9429621656194a96492549154)) = box36647_12_gram577_run8 := by decide +kernel

private def box36647_12_gram577_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram577_run8.bind (run row36647Orientation.signs 2 0x42969254))).map Grid.toRows)
private def box36647_12_gram577_run16 : Option (Grid 11) := box36647_12_gram577_run16Rows.map Grid.ofRows
private theorem box36647_12_gram577_run16_eq : (box36647_12_gram577_run8.bind (run row36647Orientation.signs 2 0x42969254)) = box36647_12_gram577_run16 := by decide +kernel

private theorem box36647_12_gram577_run : box36647_12_gram576_left.bind (run row36647Orientation.signs 18 0x42969254637285a9429621656194a9649254915485a62176a46574658694619498649564) = box36647_12_gram577_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x42969254637285a9429621656194a9649254915485a62176a46574658694619498649564 box36647_12_gram577_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x42969254637285a9429621656194a96492549154 box36647_12_gram577_run8_eq (box36647_12_gram577_run16_eq))

private def box36647_12_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram577_run16 0 0 4 5 (19612408882593) false).map Grid.toRows)
private def box36647_12_gram577_left : Option (Grid 11) := box36647_12_gram577_leftRows.map Grid.ofRows
private theorem box36647_12_gram577_left_eq : splitChild? row36647Orientation.signs box36647_12_gram577_run16 0 0 4 5 (19612408882593) false = box36647_12_gram577_left := by decide +kernel

private def box36647_12_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram577_run16 0 0 4 5 (19612408882593) true).map Grid.toRows)
private def box36647_12_gram577_right : Option (Grid 11) := box36647_12_gram577_rightRows.map Grid.ofRows
private theorem box36647_12_gram577_right_eq : splitChild? row36647Orientation.signs box36647_12_gram577_run16 0 0 4 5 (19612408882593) true = box36647_12_gram577_right := by decide +kernel

private def box36647_12_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram577_left.bind (run row36647Orientation.signs 8 0xa210a09880959054a083a342a961a0614051502143a8809598549154215450626052a32185a93176a46542652165619495649854915471546154425190515041))).map Grid.toRows)
private def box36647_12_gram578_run0 : Option (Grid 11) := box36647_12_gram578_run0Rows.map Grid.ofRows
private theorem box36647_12_gram578_run0_eq : (box36647_12_gram577_left.bind (run row36647Orientation.signs 8 0xa210a09880959054a083a342a961a0614051502143a8809598549154215450626052a32185a93176a46542652165619495649854915471546154425190515041)) = box36647_12_gram578_run0 := by decide +kernel

private def box36647_12_gram578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram578_run0.bind (run row36647Orientation.signs 8 0xa210a09880959054a083a342a961a0614051502143a8809598549154215450626052a32185a93176a465426521656194))).map Grid.toRows)
private def box36647_12_gram578_run8 : Option (Grid 11) := box36647_12_gram578_run8Rows.map Grid.ofRows
private theorem box36647_12_gram578_run8_eq : (box36647_12_gram578_run0.bind (run row36647Orientation.signs 8 0xa210a09880959054a083a342a961a0614051502143a8809598549154215450626052a32185a93176a465426521656194)) = box36647_12_gram578_run8 := by decide +kernel

private def box36647_12_gram578_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram578_run8.bind (run row36647Orientation.signs 8 0xa210a09880959054a083a342a961a0614051502143a880959854915421545062))).map Grid.toRows)
private def box36647_12_gram578_run16 : Option (Grid 11) := box36647_12_gram578_run16Rows.map Grid.ofRows
private theorem box36647_12_gram578_run16_eq : (box36647_12_gram578_run8.bind (run row36647Orientation.signs 8 0xa210a09880959054a083a342a961a0614051502143a880959854915421545062)) = box36647_12_gram578_run16 := by decide +kernel

private def box36647_12_gram578_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram578_run16.bind (run row36647Orientation.signs 8 0xa210a09880959054a083a342a961a061))).map Grid.toRows)
private def box36647_12_gram578_run24 : Option (Grid 11) := box36647_12_gram578_run24Rows.map Grid.ofRows
private theorem box36647_12_gram578_run24_eq : (box36647_12_gram578_run16.bind (run row36647Orientation.signs 8 0xa210a09880959054a083a342a961a061)) = box36647_12_gram578_run24 := by decide +kernel

private theorem box36647_12_gram578_run : box36647_12_gram577_left.bind (run row36647Orientation.signs 32 0xa210a09880959054a083a342a961a0614051502143a8809598549154215450626052a32185a93176a46542652165619495649854915471546154425190515041) = box36647_12_gram578_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0xa210a09880959054a083a342a961a0614051502143a8809598549154215450626052a32185a93176a46542652165619495649854915471546154425190515041 box36647_12_gram578_run0_eq (run_from_eq row36647Orientation.signs 8 16 0xa210a09880959054a083a342a961a0614051502143a8809598549154215450626052a32185a93176a465426521656194 box36647_12_gram578_run8_eq (run_from_eq row36647Orientation.signs 8 8 0xa210a09880959054a083a342a961a0614051502143a880959854915421545062 box36647_12_gram578_run16_eq (box36647_12_gram578_run24_eq)))

def box36647_12_gram578 : Tree 11 := .close 32 0xa210a09880959054a083a342a961a0614051502143a8809598549154215450626052a32185a93176a46542652165619495649854915471546154425190515041
private theorem box36647_12_gram578_checked : box36647_12_gram578.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram577_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram578_run (by decide +kernel)

private def box36647_12_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram577_right.bind (run row36647Orientation.signs 8 0x9820821082a9819580959085985492549054a96190514051502185a942966194a964956498549254915461542154a4524251))).map Grid.toRows)
private def box36647_12_gram579_run0 : Option (Grid 11) := box36647_12_gram579_run0Rows.map Grid.ofRows
private theorem box36647_12_gram579_run0_eq : (box36647_12_gram577_right.bind (run row36647Orientation.signs 8 0x9820821082a9819580959085985492549054a96190514051502185a942966194a964956498549254915461542154a4524251)) = box36647_12_gram579_run0 := by decide +kernel

private def box36647_12_gram579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram579_run0.bind (run row36647Orientation.signs 8 0x9820821082a9819580959085985492549054a96190514051502185a942966194a964))).map Grid.toRows)
private def box36647_12_gram579_run8 : Option (Grid 11) := box36647_12_gram579_run8Rows.map Grid.ofRows
private theorem box36647_12_gram579_run8_eq : (box36647_12_gram579_run0.bind (run row36647Orientation.signs 8 0x9820821082a9819580959085985492549054a96190514051502185a942966194a964)) = box36647_12_gram579_run8 := by decide +kernel

private def box36647_12_gram579_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram579_run8.bind (run row36647Orientation.signs 8 0x9820821082a9819580959085985492549054))).map Grid.toRows)
private def box36647_12_gram579_run16 : Option (Grid 11) := box36647_12_gram579_run16Rows.map Grid.ofRows
private theorem box36647_12_gram579_run16_eq : (box36647_12_gram579_run8.bind (run row36647Orientation.signs 8 0x9820821082a9819580959085985492549054)) = box36647_12_gram579_run16 := by decide +kernel

private def box36647_12_gram579_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram579_run16.bind (run row36647Orientation.signs 1 0x9820))).map Grid.toRows)
private def box36647_12_gram579_run24 : Option (Grid 11) := box36647_12_gram579_run24Rows.map Grid.ofRows
private theorem box36647_12_gram579_run24_eq : (box36647_12_gram579_run16.bind (run row36647Orientation.signs 1 0x9820)) = box36647_12_gram579_run24 := by decide +kernel

private theorem box36647_12_gram579_run : box36647_12_gram577_right.bind (run row36647Orientation.signs 25 0x9820821082a9819580959085985492549054a96190514051502185a942966194a964956498549254915461542154a4524251) = box36647_12_gram579_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x9820821082a9819580959085985492549054a96190514051502185a942966194a964956498549254915461542154a4524251 box36647_12_gram579_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x9820821082a9819580959085985492549054a96190514051502185a942966194a964 box36647_12_gram579_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x9820821082a9819580959085985492549054 box36647_12_gram579_run16_eq (box36647_12_gram579_run24_eq)))

def box36647_12_gram579 : Tree 11 := .close 25 0x9820821082a9819580959085985492549054a96190514051502185a942966194a964956498549254915461542154a4524251
private theorem box36647_12_gram579_checked : box36647_12_gram579.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram577_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram579_run (by decide +kernel)

def box36647_12_gram577 : Tree 11 := .split 18 0x42969254637285a9429621656194a9649254915485a62176a46574658694619498649564 4 5 (19612408882593) box36647_12_gram578 box36647_12_gram579
private theorem box36647_12_gram577_checked : box36647_12_gram577.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram576_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram577_run box36647_12_gram577_left_eq box36647_12_gram577_right_eq box36647_12_gram578_checked box36647_12_gram579_checked

private def box36647_12_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram576_right.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a961a021402185a943a8809598546152a96190514051a321502185a9317671659864215463726152854282a9216586a46194a96491546152a465426598649564))).map Grid.toRows)
private def box36647_12_gram580_run0 : Option (Grid 11) := box36647_12_gram580_run0Rows.map Grid.ofRows
private theorem box36647_12_gram580_run0_eq : (box36647_12_gram576_right.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a961a021402185a943a8809598546152a96190514051a321502185a9317671659864215463726152854282a9216586a46194a96491546152a465426598649564)) = box36647_12_gram580_run0 := by decide +kernel

private def box36647_12_gram580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram580_run0.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a961a021402185a943a8809598546152a96190514051a321502185a9317671659864215463726152854282a9216586a4))).map Grid.toRows)
private def box36647_12_gram580_run8 : Option (Grid 11) := box36647_12_gram580_run8Rows.map Grid.ofRows
private theorem box36647_12_gram580_run8_eq : (box36647_12_gram580_run0.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a961a021402185a943a8809598546152a96190514051a321502185a9317671659864215463726152854282a9216586a4)) = box36647_12_gram580_run8 := by decide +kernel

private def box36647_12_gram580_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram580_run8.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a961a021402185a943a8809598546152a96190514051a321502185a931767165))).map Grid.toRows)
private def box36647_12_gram580_run16 : Option (Grid 11) := box36647_12_gram580_run16Rows.map Grid.ofRows
private theorem box36647_12_gram580_run16_eq : (box36647_12_gram580_run8.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a961a021402185a943a8809598546152a96190514051a321502185a931767165)) = box36647_12_gram580_run16 := by decide +kernel

private def box36647_12_gram580_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram580_run16.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a961a021402185a943a8809598546152))).map Grid.toRows)
private def box36647_12_gram580_run24 : Option (Grid 11) := box36647_12_gram580_run24Rows.map Grid.ofRows
private theorem box36647_12_gram580_run24_eq : (box36647_12_gram580_run16.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a961a021402185a943a8809598546152)) = box36647_12_gram580_run24 := by decide +kernel

private def box36647_12_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram580_run24.bind (run row36647Orientation.signs 7 0xa210a098985490548054a083a342))).map Grid.toRows)
private def box36647_12_gram580_run32 : Option (Grid 11) := box36647_12_gram580_run32Rows.map Grid.ofRows
private theorem box36647_12_gram580_run32_eq : (box36647_12_gram580_run24.bind (run row36647Orientation.signs 7 0xa210a098985490548054a083a342)) = box36647_12_gram580_run32 := by decide +kernel

private theorem box36647_12_gram580_run : box36647_12_gram576_right.bind (run row36647Orientation.signs 39 0xa210a098985490548054a083a342a961a021402185a943a8809598546152a96190514051a321502185a9317671659864215463726152854282a9216586a46194a96491546152a465426598649564) = box36647_12_gram580_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0xa210a098985490548054a083a342a961a021402185a943a8809598546152a96190514051a321502185a9317671659864215463726152854282a9216586a46194a96491546152a465426598649564 box36647_12_gram580_run0_eq (run_from_eq row36647Orientation.signs 8 23 0xa210a098985490548054a083a342a961a021402185a943a8809598546152a96190514051a321502185a9317671659864215463726152854282a9216586a4 box36647_12_gram580_run8_eq (run_from_eq row36647Orientation.signs 8 15 0xa210a098985490548054a083a342a961a021402185a943a8809598546152a96190514051a321502185a931767165 box36647_12_gram580_run16_eq (run_from_eq row36647Orientation.signs 8 7 0xa210a098985490548054a083a342a961a021402185a943a8809598546152 box36647_12_gram580_run24_eq (box36647_12_gram580_run32_eq))))

def box36647_12_gram580 : Tree 11 := .close 39 0xa210a098985490548054a083a342a961a021402185a943a8809598546152a96190514051a321502185a9317671659864215463726152854282a9216586a46194a96491546152a465426598649564
private theorem box36647_12_gram580_checked : box36647_12_gram580.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram576_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram580_run (by decide +kernel)

def box36647_12_gram576 : Tree 11 := .split 4 0x91549564a0624251 4 6 (-162524551325044) box36647_12_gram577 box36647_12_gram580
private theorem box36647_12_gram576_checked : box36647_12_gram576.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram572_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram576_run box36647_12_gram576_left_eq box36647_12_gram576_right_eq box36647_12_gram577_checked box36647_12_gram580_checked

def box36647_12_gram572 : Tree 11 := .split 4 0x76a5a75282a6a265 4 5 (13398837472052) box36647_12_gram573 box36647_12_gram576
private theorem box36647_12_gram572_checked : box36647_12_gram572.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram571_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram572_run box36647_12_gram572_left_eq box36647_12_gram572_right_eq box36647_12_gram573_checked box36647_12_gram576_checked

private def box36647_12_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram571_right.bind (run row36647Orientation.signs 8 0xa210a0838043a3614051312043a8a1757165a37263725062615232a1a361a061327031202175615232a131762176a475a1756175716563726072a062615270417496217676a561757165a7527652615272a521a5a7657465a265))).map Grid.toRows)
private def box36647_12_gram581_run0 : Option (Grid 11) := box36647_12_gram581_run0Rows.map Grid.ofRows
private theorem box36647_12_gram581_run0_eq : (box36647_12_gram571_right.bind (run row36647Orientation.signs 8 0xa210a0838043a3614051312043a8a1757165a37263725062615232a1a361a061327031202175615232a131762176a475a1756175716563726072a062615270417496217676a561757165a7527652615272a521a5a7657465a265)) = box36647_12_gram581_run0 := by decide +kernel

private def box36647_12_gram581_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram581_run0.bind (run row36647Orientation.signs 8 0xa210a0838043a3614051312043a8a1757165a37263725062615232a1a361a061327031202175615232a131762176a475a1756175716563726072a062615270417496217676a561757165))).map Grid.toRows)
private def box36647_12_gram581_run8 : Option (Grid 11) := box36647_12_gram581_run8Rows.map Grid.ofRows
private theorem box36647_12_gram581_run8_eq : (box36647_12_gram581_run0.bind (run row36647Orientation.signs 8 0xa210a0838043a3614051312043a8a1757165a37263725062615232a1a361a061327031202175615232a131762176a475a1756175716563726072a062615270417496217676a561757165)) = box36647_12_gram581_run8 := by decide +kernel

private def box36647_12_gram581_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram581_run8.bind (run row36647Orientation.signs 8 0xa210a0838043a3614051312043a8a1757165a37263725062615232a1a361a061327031202175615232a131762176a475a1756175716563726072))).map Grid.toRows)
private def box36647_12_gram581_run16 : Option (Grid 11) := box36647_12_gram581_run16Rows.map Grid.ofRows
private theorem box36647_12_gram581_run16_eq : (box36647_12_gram581_run8.bind (run row36647Orientation.signs 8 0xa210a0838043a3614051312043a8a1757165a37263725062615232a1a361a061327031202175615232a131762176a475a1756175716563726072)) = box36647_12_gram581_run16 := by decide +kernel

private def box36647_12_gram581_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram581_run16.bind (run row36647Orientation.signs 8 0xa210a0838043a3614051312043a8a1757165a37263725062615232a1a361a061327031202175615232a1))).map Grid.toRows)
private def box36647_12_gram581_run24 : Option (Grid 11) := box36647_12_gram581_run24Rows.map Grid.ofRows
private theorem box36647_12_gram581_run24_eq : (box36647_12_gram581_run16.bind (run row36647Orientation.signs 8 0xa210a0838043a3614051312043a8a1757165a37263725062615232a1a361a061327031202175615232a1)) = box36647_12_gram581_run24 := by decide +kernel

private def box36647_12_gram581_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram581_run24.bind (run row36647Orientation.signs 8 0xa210a0838043a3614051312043a8a1757165a372637250626152))).map Grid.toRows)
private def box36647_12_gram581_run32 : Option (Grid 11) := box36647_12_gram581_run32Rows.map Grid.ofRows
private theorem box36647_12_gram581_run32_eq : (box36647_12_gram581_run24.bind (run row36647Orientation.signs 8 0xa210a0838043a3614051312043a8a1757165a372637250626152)) = box36647_12_gram581_run32 := by decide +kernel

private def box36647_12_gram581_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram581_run32.bind (run row36647Orientation.signs 5 0xa210a0838043a3614051))).map Grid.toRows)
private def box36647_12_gram581_run40 : Option (Grid 11) := box36647_12_gram581_run40Rows.map Grid.ofRows
private theorem box36647_12_gram581_run40_eq : (box36647_12_gram581_run32.bind (run row36647Orientation.signs 5 0xa210a0838043a3614051)) = box36647_12_gram581_run40 := by decide +kernel

private theorem box36647_12_gram581_run : box36647_12_gram571_right.bind (run row36647Orientation.signs 45 0xa210a0838043a3614051312043a8a1757165a37263725062615232a1a361a061327031202175615232a131762176a475a1756175716563726072a062615270417496217676a561757165a7527652615272a521a5a7657465a265) = box36647_12_gram581_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0xa210a0838043a3614051312043a8a1757165a37263725062615232a1a361a061327031202175615232a131762176a475a1756175716563726072a062615270417496217676a561757165a7527652615272a521a5a7657465a265 box36647_12_gram581_run0_eq (run_from_eq row36647Orientation.signs 8 29 0xa210a0838043a3614051312043a8a1757165a37263725062615232a1a361a061327031202175615232a131762176a475a1756175716563726072a062615270417496217676a561757165 box36647_12_gram581_run8_eq (run_from_eq row36647Orientation.signs 8 21 0xa210a0838043a3614051312043a8a1757165a37263725062615232a1a361a061327031202175615232a131762176a475a1756175716563726072 box36647_12_gram581_run16_eq (run_from_eq row36647Orientation.signs 8 13 0xa210a0838043a3614051312043a8a1757165a37263725062615232a1a361a061327031202175615232a1 box36647_12_gram581_run24_eq (run_from_eq row36647Orientation.signs 8 5 0xa210a0838043a3614051312043a8a1757165a372637250626152 box36647_12_gram581_run32_eq (box36647_12_gram581_run40_eq)))))

def box36647_12_gram581 : Tree 11 := .close 45 0xa210a0838043a3614051312043a8a1757165a37263725062615232a1a361a061327031202175615232a131762176a475a1756175716563726072a062615270417496217676a561757165a7527652615272a521a5a7657465a265
private theorem box36647_12_gram581_checked : box36647_12_gram581.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram571_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram581_run (by decide +kernel)

def box36647_12_gram571 : Tree 11 := .split 3 0x427674964296 5 6 (187378836967208) box36647_12_gram572 box36647_12_gram581
private theorem box36647_12_gram571_checked : box36647_12_gram571.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram561_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram571_run box36647_12_gram571_left_eq box36647_12_gram571_right_eq box36647_12_gram572_checked box36647_12_gram581_checked

def box36647_12_gram561 : Tree 11 := .split 3 0x9154a4514051 4 6 (-174951694146126) box36647_12_gram562 box36647_12_gram571
private theorem box36647_12_gram561_checked : box36647_12_gram561.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram560_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram561_run box36647_12_gram561_left_eq box36647_12_gram561_right_eq box36647_12_gram562_checked box36647_12_gram571_checked

private def box36647_12_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram560_right.bind (run row36647Orientation.signs 4 0x7465865442514051))).map Grid.toRows)
private def box36647_12_gram582_run0 : Option (Grid 11) := box36647_12_gram582_run0Rows.map Grid.ofRows
private theorem box36647_12_gram582_run0_eq : (box36647_12_gram560_right.bind (run row36647Orientation.signs 4 0x7465865442514051)) = box36647_12_gram582_run0 := by decide +kernel

private theorem box36647_12_gram582_run : box36647_12_gram560_right.bind (run row36647Orientation.signs 4 0x7465865442514051) = box36647_12_gram582_run0 :=
  box36647_12_gram582_run0_eq

private def box36647_12_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram582_run0 0 0 4 6 (-174951694146126) false).map Grid.toRows)
private def box36647_12_gram582_left : Option (Grid 11) := box36647_12_gram582_leftRows.map Grid.ofRows
private theorem box36647_12_gram582_left_eq : splitChild? row36647Orientation.signs box36647_12_gram582_run0 0 0 4 6 (-174951694146126) false = box36647_12_gram582_left := by decide +kernel

private def box36647_12_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram582_run0 0 0 4 6 (-174951694146126) true).map Grid.toRows)
private def box36647_12_gram582_right : Option (Grid 11) := box36647_12_gram582_rightRows.map Grid.ofRows
private theorem box36647_12_gram582_right_eq : splitChild? row36647Orientation.signs box36647_12_gram582_run0 0 0 4 6 (-174951694146126) true = box36647_12_gram582_right := by decide +kernel

private def box36647_12_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram582_left.bind (run row36647Orientation.signs 8 0x74964296769492547496429692544297a49674659564))).map Grid.toRows)
private def box36647_12_gram583_run0 : Option (Grid 11) := box36647_12_gram583_run0Rows.map Grid.ofRows
private theorem box36647_12_gram583_run0_eq : (box36647_12_gram582_left.bind (run row36647Orientation.signs 8 0x74964296769492547496429692544297a49674659564)) = box36647_12_gram583_run0 := by decide +kernel

private def box36647_12_gram583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram583_run0.bind (run row36647Orientation.signs 3 0x749642967694))).map Grid.toRows)
private def box36647_12_gram583_run8 : Option (Grid 11) := box36647_12_gram583_run8Rows.map Grid.ofRows
private theorem box36647_12_gram583_run8_eq : (box36647_12_gram583_run0.bind (run row36647Orientation.signs 3 0x749642967694)) = box36647_12_gram583_run8 := by decide +kernel

private theorem box36647_12_gram583_run : box36647_12_gram582_left.bind (run row36647Orientation.signs 11 0x74964296769492547496429692544297a49674659564) = box36647_12_gram583_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x74964296769492547496429692544297a49674659564 box36647_12_gram583_run0_eq (box36647_12_gram583_run8_eq)

private def box36647_12_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram583_run8 0 0 4 5 (38253123114217) false).map Grid.toRows)
private def box36647_12_gram583_left : Option (Grid 11) := box36647_12_gram583_leftRows.map Grid.ofRows
private theorem box36647_12_gram583_left_eq : splitChild? row36647Orientation.signs box36647_12_gram583_run8 0 0 4 5 (38253123114217) false = box36647_12_gram583_left := by decide +kernel

private def box36647_12_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram583_run8 0 0 4 5 (38253123114217) true).map Grid.toRows)
private def box36647_12_gram583_right : Option (Grid 11) := box36647_12_gram583_rightRows.map Grid.ofRows
private theorem box36647_12_gram583_right_eq : splitChild? row36647Orientation.signs box36647_12_gram583_run8 0 0 4 5 (38253123114217) true = box36647_12_gram583_right := by decide +kernel

private def box36647_12_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram583_left.bind (run row36647Orientation.signs 8 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a342405185a921a943a8749642969276985476549254956250626052a342a96185a674964296a475a17561947654925491547154615443725062a752a452605242517041749642962176a765a26565946194a96495648654765492549154815471544251))).map Grid.toRows)
private def box36647_12_gram584_run0 : Option (Grid 11) := box36647_12_gram584_run0Rows.map Grid.ofRows
private theorem box36647_12_gram584_run0_eq : (box36647_12_gram583_left.bind (run row36647Orientation.signs 8 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a342405185a921a943a8749642969276985476549254956250626052a342a96185a674964296a475a17561947654925491547154615443725062a752a452605242517041749642962176a765a26565946194a96495648654765492549154815471544251)) = box36647_12_gram584_run0 := by decide +kernel

private def box36647_12_gram584_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram584_run0.bind (run row36647Orientation.signs 8 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a342405185a921a943a8749642969276985476549254956250626052a342a96185a674964296a475a17561947654925491547154615443725062a752a452605242517041749642962176a765a26565946194a964))).map Grid.toRows)
private def box36647_12_gram584_run8 : Option (Grid 11) := box36647_12_gram584_run8Rows.map Grid.ofRows
private theorem box36647_12_gram584_run8_eq : (box36647_12_gram584_run0.bind (run row36647Orientation.signs 8 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a342405185a921a943a8749642969276985476549254956250626052a342a96185a674964296a475a17561947654925491547154615443725062a752a452605242517041749642962176a765a26565946194a964)) = box36647_12_gram584_run8 := by decide +kernel

private def box36647_12_gram584_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram584_run8.bind (run row36647Orientation.signs 8 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a342405185a921a943a8749642969276985476549254956250626052a342a96185a674964296a475a17561947654925491547154615443725062a752a452605242517041))).map Grid.toRows)
private def box36647_12_gram584_run16 : Option (Grid 11) := box36647_12_gram584_run16Rows.map Grid.ofRows
private theorem box36647_12_gram584_run16_eq : (box36647_12_gram584_run8.bind (run row36647Orientation.signs 8 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a342405185a921a943a8749642969276985476549254956250626052a342a96185a674964296a475a17561947654925491547154615443725062a752a452605242517041)) = box36647_12_gram584_run16 := by decide +kernel

private def box36647_12_gram584_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram584_run16.bind (run row36647Orientation.signs 8 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a342405185a921a943a8749642969276985476549254956250626052a342a96185a674964296a475a17561947654925491547154))).map Grid.toRows)
private def box36647_12_gram584_run24 : Option (Grid 11) := box36647_12_gram584_run24Rows.map Grid.ofRows
private theorem box36647_12_gram584_run24_eq : (box36647_12_gram584_run16.bind (run row36647Orientation.signs 8 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a342405185a921a943a8749642969276985476549254956250626052a342a96185a674964296a475a17561947654925491547154)) = box36647_12_gram584_run24 := by decide +kernel

private def box36647_12_gram584_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram584_run24.bind (run row36647Orientation.signs 8 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a342405185a921a943a8749642969276985476549254956250626052a342a96185a67496))).map Grid.toRows)
private def box36647_12_gram584_run32 : Option (Grid 11) := box36647_12_gram584_run32Rows.map Grid.ofRows
private theorem box36647_12_gram584_run32_eq : (box36647_12_gram584_run24.bind (run row36647Orientation.signs 8 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a342405185a921a943a8749642969276985476549254956250626052a342a96185a67496)) = box36647_12_gram584_run32 := by decide +kernel

private def box36647_12_gram584_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram584_run32.bind (run row36647Orientation.signs 8 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a342405185a921a943a874964296927698547654))).map Grid.toRows)
private def box36647_12_gram584_run40 : Option (Grid 11) := box36647_12_gram584_run40Rows.map Grid.ofRows
private theorem box36647_12_gram584_run40_eq : (box36647_12_gram584_run32.bind (run row36647Orientation.signs 8 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a342405185a921a943a874964296927698547654)) = box36647_12_gram584_run40 := by decide +kernel

private def box36647_12_gram584_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram584_run40.bind (run row36647Orientation.signs 8 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a3424051))).map Grid.toRows)
private def box36647_12_gram584_run48 : Option (Grid 11) := box36647_12_gram584_run48Rows.map Grid.ofRows
private theorem box36647_12_gram584_run48_eq : (box36647_12_gram584_run40.bind (run row36647Orientation.signs 8 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a3424051)) = box36647_12_gram584_run48 := by decide +kernel

private def box36647_12_gram584_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram584_run48.bind (run row36647Orientation.signs 8 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a175985476549254))).map Grid.toRows)
private def box36647_12_gram584_run56 : Option (Grid 11) := box36647_12_gram584_run56Rows.map Grid.ofRows
private theorem box36647_12_gram584_run56_eq : (box36647_12_gram584_run48.bind (run row36647Orientation.signs 8 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a175985476549254)) = box36647_12_gram584_run56 := by decide +kernel

private def box36647_12_gram584_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram584_run56.bind (run row36647Orientation.signs 8 0x524121a0a120a210a17571542154a083a3428041a021327043a8))).map Grid.toRows)
private def box36647_12_gram584_run64 : Option (Grid 11) := box36647_12_gram584_run64Rows.map Grid.ofRows
private theorem box36647_12_gram584_run64_eq : (box36647_12_gram584_run56.bind (run row36647Orientation.signs 8 0x524121a0a120a210a17571542154a083a3428041a021327043a8)) = box36647_12_gram584_run64 := by decide +kernel

private def box36647_12_gram584_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram584_run64.bind (run row36647Orientation.signs 5 0x524121a0a120a210a175))).map Grid.toRows)
private def box36647_12_gram584_run72 : Option (Grid 11) := box36647_12_gram584_run72Rows.map Grid.ofRows
private theorem box36647_12_gram584_run72_eq : (box36647_12_gram584_run64.bind (run row36647Orientation.signs 5 0x524121a0a120a210a175)) = box36647_12_gram584_run72 := by decide +kernel

private theorem box36647_12_gram584_run : box36647_12_gram583_left.bind (run row36647Orientation.signs 77 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a342405185a921a943a8749642969276985476549254956250626052a342a96185a674964296a475a17561947654925491547154615443725062a752a452605242517041749642962176a765a26565946194a96495648654765492549154815471544251) = box36647_12_gram584_run72 :=
  run_from_eq row36647Orientation.signs 8 69 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a342405185a921a943a8749642969276985476549254956250626052a342a96185a674964296a475a17561947654925491547154615443725062a752a452605242517041749642962176a765a26565946194a96495648654765492549154815471544251 box36647_12_gram584_run0_eq (run_from_eq row36647Orientation.signs 8 61 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a342405185a921a943a8749642969276985476549254956250626052a342a96185a674964296a475a17561947654925491547154615443725062a752a452605242517041749642962176a765a26565946194a964 box36647_12_gram584_run8_eq (run_from_eq row36647Orientation.signs 8 53 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a342405185a921a943a8749642969276985476549254956250626052a342a96185a674964296a475a17561947654925491547154615443725062a752a452605242517041 box36647_12_gram584_run16_eq (run_from_eq row36647Orientation.signs 8 45 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a342405185a921a943a8749642969276985476549254956250626052a342a96185a674964296a475a17561947654925491547154 box36647_12_gram584_run24_eq (run_from_eq row36647Orientation.signs 8 37 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a342405185a921a943a8749642969276985476549254956250626052a342a96185a67496 box36647_12_gram584_run32_eq (run_from_eq row36647Orientation.signs 8 29 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a342405185a921a943a874964296927698547654 box36647_12_gram584_run40_eq (run_from_eq row36647Orientation.signs 8 21 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a3424051 box36647_12_gram584_run48_eq (run_from_eq row36647Orientation.signs 8 13 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a175985476549254 box36647_12_gram584_run56_eq (run_from_eq row36647Orientation.signs 8 5 0x524121a0a120a210a17571542154a083a3428041a021327043a8 box36647_12_gram584_run64_eq (box36647_12_gram584_run72_eq)))))))))

def box36647_12_gram584 : Tree 11 := .close 77 0x524121a0a120a210a17571542154a083a3428041a021327043a874964296a4958195a1759854765492549154715421549562a062a452a342405185a921a943a8749642969276985476549254956250626052a342a96185a674964296a475a17561947654925491547154615443725062a752a452605242517041749642962176a765a26565946194a96495648654765492549154815471544251
private theorem box36647_12_gram584_checked : box36647_12_gram584.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram583_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram584_run (by decide +kernel)

private def box36647_12_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram583_right.bind (run row36647Orientation.signs 6 0x749676946497749674657654))).map Grid.toRows)
private def box36647_12_gram585_run0 : Option (Grid 11) := box36647_12_gram585_run0Rows.map Grid.ofRows
private theorem box36647_12_gram585_run0_eq : (box36647_12_gram583_right.bind (run row36647Orientation.signs 6 0x749676946497749674657654)) = box36647_12_gram585_run0 := by decide +kernel

private theorem box36647_12_gram585_run : box36647_12_gram583_right.bind (run row36647Orientation.signs 6 0x749676946497749674657654) = box36647_12_gram585_run0 :=
  box36647_12_gram585_run0_eq

def box36647_12_gram585 : Tree 11 := .close 6 0x749676946497749674657654
private theorem box36647_12_gram585_checked : box36647_12_gram585.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram583_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram585_run (by decide +kernel)

def box36647_12_gram583 : Tree 11 := .split 11 0x74964296769492547496429692544297a49674659564 4 5 (38253123114217) box36647_12_gram584 box36647_12_gram585
private theorem box36647_12_gram583_checked : box36647_12_gram583.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram582_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram583_run box36647_12_gram583_left_eq box36647_12_gram583_right_eq box36647_12_gram584_checked box36647_12_gram585_checked

private def box36647_12_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram582_right.bind (run row36647Orientation.signs 8 0x429692549562429692549562925495624296925495624296925442969254704242767496429698649564))).map Grid.toRows)
private def box36647_12_gram586_run0 : Option (Grid 11) := box36647_12_gram586_run0Rows.map Grid.ofRows
private theorem box36647_12_gram586_run0_eq : (box36647_12_gram582_right.bind (run row36647Orientation.signs 8 0x429692549562429692549562925495624296925495624296925442969254704242767496429698649564)) = box36647_12_gram586_run0 := by decide +kernel

private def box36647_12_gram586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram586_run0.bind (run row36647Orientation.signs 8 0x4296925495624296925495629254956242969254956242969254))).map Grid.toRows)
private def box36647_12_gram586_run8 : Option (Grid 11) := box36647_12_gram586_run8Rows.map Grid.ofRows
private theorem box36647_12_gram586_run8_eq : (box36647_12_gram586_run0.bind (run row36647Orientation.signs 8 0x4296925495624296925495629254956242969254956242969254)) = box36647_12_gram586_run8 := by decide +kernel

private def box36647_12_gram586_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram586_run8.bind (run row36647Orientation.signs 5 0x42969254956242969254))).map Grid.toRows)
private def box36647_12_gram586_run16 : Option (Grid 11) := box36647_12_gram586_run16Rows.map Grid.ofRows
private theorem box36647_12_gram586_run16_eq : (box36647_12_gram586_run8.bind (run row36647Orientation.signs 5 0x42969254956242969254)) = box36647_12_gram586_run16 := by decide +kernel

private theorem box36647_12_gram586_run : box36647_12_gram582_right.bind (run row36647Orientation.signs 21 0x429692549562429692549562925495624296925495624296925442969254704242767496429698649564) = box36647_12_gram586_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x429692549562429692549562925495624296925495624296925442969254704242767496429698649564 box36647_12_gram586_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x4296925495624296925495629254956242969254956242969254 box36647_12_gram586_run8_eq (box36647_12_gram586_run16_eq))

private def box36647_12_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram586_run16 0 0 5 6 (187378836967208) false).map Grid.toRows)
private def box36647_12_gram586_left : Option (Grid 11) := box36647_12_gram586_leftRows.map Grid.ofRows
private theorem box36647_12_gram586_left_eq : splitChild? row36647Orientation.signs box36647_12_gram586_run16 0 0 5 6 (187378836967208) false = box36647_12_gram586_left := by decide +kernel

private def box36647_12_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram586_run16 0 0 5 6 (187378836967208) true).map Grid.toRows)
private def box36647_12_gram586_right : Option (Grid 11) := box36647_12_gram586_rightRows.map Grid.ofRows
private theorem box36647_12_gram586_right_eq : splitChild? row36647Orientation.signs box36647_12_gram586_run16 0 0 5 6 (187378836967208) true = box36647_12_gram586_right := by decide +kernel

private def box36647_12_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram586_left.bind (run row36647Orientation.signs 8 0x42969254915471a29562a452615282a742966194925495628742823082a74296925491549562874282a7429692549562a0624296927676a5a96492549562a7528742425182a6429621a5a475a765a26592549562))).map Grid.toRows)
private def box36647_12_gram587_run0 : Option (Grid 11) := box36647_12_gram587_run0Rows.map Grid.ofRows
private theorem box36647_12_gram587_run0_eq : (box36647_12_gram586_left.bind (run row36647Orientation.signs 8 0x42969254915471a29562a452615282a742966194925495628742823082a74296925491549562874282a7429692549562a0624296927676a5a96492549562a7528742425182a6429621a5a475a765a26592549562)) = box36647_12_gram587_run0 := by decide +kernel

private def box36647_12_gram587_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram587_run0.bind (run row36647Orientation.signs 8 0x42969254915471a29562a452615282a742966194925495628742823082a74296925491549562874282a7429692549562a0624296927676a5a96492549562a75287424251))).map Grid.toRows)
private def box36647_12_gram587_run8 : Option (Grid 11) := box36647_12_gram587_run8Rows.map Grid.ofRows
private theorem box36647_12_gram587_run8_eq : (box36647_12_gram587_run0.bind (run row36647Orientation.signs 8 0x42969254915471a29562a452615282a742966194925495628742823082a74296925491549562874282a7429692549562a0624296927676a5a96492549562a75287424251)) = box36647_12_gram587_run8 := by decide +kernel

private def box36647_12_gram587_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram587_run8.bind (run row36647Orientation.signs 8 0x42969254915471a29562a452615282a742966194925495628742823082a74296925491549562874282a7429692549562a0624296))).map Grid.toRows)
private def box36647_12_gram587_run16 : Option (Grid 11) := box36647_12_gram587_run16Rows.map Grid.ofRows
private theorem box36647_12_gram587_run16_eq : (box36647_12_gram587_run8.bind (run row36647Orientation.signs 8 0x42969254915471a29562a452615282a742966194925495628742823082a74296925491549562874282a7429692549562a0624296)) = box36647_12_gram587_run16 := by decide +kernel

private def box36647_12_gram587_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram587_run16.bind (run row36647Orientation.signs 8 0x42969254915471a29562a452615282a742966194925495628742823082a7429692549154))).map Grid.toRows)
private def box36647_12_gram587_run24 : Option (Grid 11) := box36647_12_gram587_run24Rows.map Grid.ofRows
private theorem box36647_12_gram587_run24_eq : (box36647_12_gram587_run16.bind (run row36647Orientation.signs 8 0x42969254915471a29562a452615282a742966194925495628742823082a7429692549154)) = box36647_12_gram587_run24 := by decide +kernel

private def box36647_12_gram587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram587_run24.bind (run row36647Orientation.signs 8 0x42969254915471a29562a452615282a742966194))).map Grid.toRows)
private def box36647_12_gram587_run32 : Option (Grid 11) := box36647_12_gram587_run32Rows.map Grid.ofRows
private theorem box36647_12_gram587_run32_eq : (box36647_12_gram587_run24.bind (run row36647Orientation.signs 8 0x42969254915471a29562a452615282a742966194)) = box36647_12_gram587_run32 := by decide +kernel

private def box36647_12_gram587_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram587_run32.bind (run row36647Orientation.signs 2 0x42969254))).map Grid.toRows)
private def box36647_12_gram587_run40 : Option (Grid 11) := box36647_12_gram587_run40Rows.map Grid.ofRows
private theorem box36647_12_gram587_run40_eq : (box36647_12_gram587_run32.bind (run row36647Orientation.signs 2 0x42969254)) = box36647_12_gram587_run40 := by decide +kernel

private theorem box36647_12_gram587_run : box36647_12_gram586_left.bind (run row36647Orientation.signs 42 0x42969254915471a29562a452615282a742966194925495628742823082a74296925491549562874282a7429692549562a0624296927676a5a96492549562a7528742425182a6429621a5a475a765a26592549562) = box36647_12_gram587_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x42969254915471a29562a452615282a742966194925495628742823082a74296925491549562874282a7429692549562a0624296927676a5a96492549562a7528742425182a6429621a5a475a765a26592549562 box36647_12_gram587_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x42969254915471a29562a452615282a742966194925495628742823082a74296925491549562874282a7429692549562a0624296927676a5a96492549562a75287424251 box36647_12_gram587_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x42969254915471a29562a452615282a742966194925495628742823082a74296925491549562874282a7429692549562a0624296 box36647_12_gram587_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x42969254915471a29562a452615282a742966194925495628742823082a7429692549154 box36647_12_gram587_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x42969254915471a29562a452615282a742966194 box36647_12_gram587_run32_eq (box36647_12_gram587_run40_eq)))))

private def box36647_12_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram587_run40 0 0 4 5 (38253123114217) false).map Grid.toRows)
private def box36647_12_gram587_left : Option (Grid 11) := box36647_12_gram587_leftRows.map Grid.ofRows
private theorem box36647_12_gram587_left_eq : splitChild? row36647Orientation.signs box36647_12_gram587_run40 0 0 4 5 (38253123114217) false = box36647_12_gram587_left := by decide +kernel

private def box36647_12_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram587_run40 0 0 4 5 (38253123114217) true).map Grid.toRows)
private def box36647_12_gram587_right : Option (Grid 11) := box36647_12_gram587_rightRows.map Grid.ofRows
private theorem box36647_12_gram587_right_eq : splitChild? row36647Orientation.signs box36647_12_gram587_run40 0 0 4 5 (38253123114217) true = box36647_12_gram587_right := by decide +kernel

private def box36647_12_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram587_left.bind (run row36647Orientation.signs 8 0xa120a210a1757165a08380436152a3424051a021502143a82154a34242962165619421949254915443729562a4524251))).map Grid.toRows)
private def box36647_12_gram588_run0 : Option (Grid 11) := box36647_12_gram588_run0Rows.map Grid.ofRows
private theorem box36647_12_gram588_run0_eq : (box36647_12_gram587_left.bind (run row36647Orientation.signs 8 0xa120a210a1757165a08380436152a3424051a021502143a82154a34242962165619421949254915443729562a4524251)) = box36647_12_gram588_run0 := by decide +kernel

private def box36647_12_gram588_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram588_run0.bind (run row36647Orientation.signs 8 0xa120a210a1757165a08380436152a3424051a021502143a82154a34242962165))).map Grid.toRows)
private def box36647_12_gram588_run8 : Option (Grid 11) := box36647_12_gram588_run8Rows.map Grid.ofRows
private theorem box36647_12_gram588_run8_eq : (box36647_12_gram588_run0.bind (run row36647Orientation.signs 8 0xa120a210a1757165a08380436152a3424051a021502143a82154a34242962165)) = box36647_12_gram588_run8 := by decide +kernel

private def box36647_12_gram588_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram588_run8.bind (run row36647Orientation.signs 8 0xa120a210a1757165a08380436152a342))).map Grid.toRows)
private def box36647_12_gram588_run16 : Option (Grid 11) := box36647_12_gram588_run16Rows.map Grid.ofRows
private theorem box36647_12_gram588_run16_eq : (box36647_12_gram588_run8.bind (run row36647Orientation.signs 8 0xa120a210a1757165a08380436152a342)) = box36647_12_gram588_run16 := by decide +kernel

private theorem box36647_12_gram588_run : box36647_12_gram587_left.bind (run row36647Orientation.signs 24 0xa120a210a1757165a08380436152a3424051a021502143a82154a34242962165619421949254915443729562a4524251) = box36647_12_gram588_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0xa120a210a1757165a08380436152a3424051a021502143a82154a34242962165619421949254915443729562a4524251 box36647_12_gram588_run0_eq (run_from_eq row36647Orientation.signs 8 8 0xa120a210a1757165a08380436152a3424051a021502143a82154a34242962165 box36647_12_gram588_run8_eq (box36647_12_gram588_run16_eq))

def box36647_12_gram588 : Tree 11 := .close 24 0xa120a210a1757165a08380436152a3424051a021502143a82154a34242962165619421949254915443729562a4524251
private theorem box36647_12_gram588_checked : box36647_12_gram588.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram587_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram588_run (by decide +kernel)

private def box36647_12_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram587_right.bind (run row36647Orientation.signs 8 0x85428230321085a9429631768095716532a49854925490544382637243729562a4526152a9424051a32150213270312085a982a94296746598549254825421549562a452a9428542a96170614251))).map Grid.toRows)
private def box36647_12_gram589_run0 : Option (Grid 11) := box36647_12_gram589_run0Rows.map Grid.ofRows
private theorem box36647_12_gram589_run0_eq : (box36647_12_gram587_right.bind (run row36647Orientation.signs 8 0x85428230321085a9429631768095716532a49854925490544382637243729562a4526152a9424051a32150213270312085a982a94296746598549254825421549562a452a9428542a96170614251)) = box36647_12_gram589_run0 := by decide +kernel

private def box36647_12_gram589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram589_run0.bind (run row36647Orientation.signs 8 0x85428230321085a9429631768095716532a49854925490544382637243729562a4526152a9424051a32150213270312085a982a942967465985492548254))).map Grid.toRows)
private def box36647_12_gram589_run8 : Option (Grid 11) := box36647_12_gram589_run8Rows.map Grid.ofRows
private theorem box36647_12_gram589_run8_eq : (box36647_12_gram589_run0.bind (run row36647Orientation.signs 8 0x85428230321085a9429631768095716532a49854925490544382637243729562a4526152a9424051a32150213270312085a982a942967465985492548254)) = box36647_12_gram589_run8 := by decide +kernel

private def box36647_12_gram589_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram589_run8.bind (run row36647Orientation.signs 8 0x85428230321085a9429631768095716532a49854925490544382637243729562a4526152a9424051a32150213270))).map Grid.toRows)
private def box36647_12_gram589_run16 : Option (Grid 11) := box36647_12_gram589_run16Rows.map Grid.ofRows
private theorem box36647_12_gram589_run16_eq : (box36647_12_gram589_run8.bind (run row36647Orientation.signs 8 0x85428230321085a9429631768095716532a49854925490544382637243729562a4526152a9424051a32150213270)) = box36647_12_gram589_run16 := by decide +kernel

private def box36647_12_gram589_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram589_run16.bind (run row36647Orientation.signs 8 0x85428230321085a9429631768095716532a4985492549054438263724372))).map Grid.toRows)
private def box36647_12_gram589_run24 : Option (Grid 11) := box36647_12_gram589_run24Rows.map Grid.ofRows
private theorem box36647_12_gram589_run24_eq : (box36647_12_gram589_run16.bind (run row36647Orientation.signs 8 0x85428230321085a9429631768095716532a4985492549054438263724372)) = box36647_12_gram589_run24 := by decide +kernel

private def box36647_12_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram589_run24.bind (run row36647Orientation.signs 7 0x85428230321085a9429631768095))).map Grid.toRows)
private def box36647_12_gram589_run32 : Option (Grid 11) := box36647_12_gram589_run32Rows.map Grid.ofRows
private theorem box36647_12_gram589_run32_eq : (box36647_12_gram589_run24.bind (run row36647Orientation.signs 7 0x85428230321085a9429631768095)) = box36647_12_gram589_run32 := by decide +kernel

private theorem box36647_12_gram589_run : box36647_12_gram587_right.bind (run row36647Orientation.signs 39 0x85428230321085a9429631768095716532a49854925490544382637243729562a4526152a9424051a32150213270312085a982a94296746598549254825421549562a452a9428542a96170614251) = box36647_12_gram589_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x85428230321085a9429631768095716532a49854925490544382637243729562a4526152a9424051a32150213270312085a982a94296746598549254825421549562a452a9428542a96170614251 box36647_12_gram589_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x85428230321085a9429631768095716532a49854925490544382637243729562a4526152a9424051a32150213270312085a982a942967465985492548254 box36647_12_gram589_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x85428230321085a9429631768095716532a49854925490544382637243729562a4526152a9424051a32150213270 box36647_12_gram589_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x85428230321085a9429631768095716532a4985492549054438263724372 box36647_12_gram589_run24_eq (box36647_12_gram589_run32_eq))))

def box36647_12_gram589 : Tree 11 := .close 39 0x85428230321085a9429631768095716532a49854925490544382637243729562a4526152a9424051a32150213270312085a982a94296746598549254825421549562a452a9428542a96170614251
private theorem box36647_12_gram589_checked : box36647_12_gram589.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram587_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram589_run (by decide +kernel)

def box36647_12_gram587 : Tree 11 := .split 42 0x42969254915471a29562a452615282a742966194925495628742823082a74296925491549562874282a7429692549562a0624296927676a5a96492549562a7528742425182a6429621a5a475a765a26592549562 4 5 (38253123114217) box36647_12_gram588 box36647_12_gram589
private theorem box36647_12_gram587_checked : box36647_12_gram587.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram586_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram587_run box36647_12_gram587_left_eq box36647_12_gram587_right_eq box36647_12_gram588_checked box36647_12_gram589_checked

private def box36647_12_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram586_right.bind (run row36647Orientation.signs 8 0xa210a175716571542154a0838043a0726152a3427041a021327043a87496429676a52195a1759254915471a2a472a3729562a752a452a052a34242517041327074964296927676a572a521a54375a7657465a26571656194925491549562))).map Grid.toRows)
private def box36647_12_gram590_run0 : Option (Grid 11) := box36647_12_gram590_run0Rows.map Grid.ofRows
private theorem box36647_12_gram590_run0_eq : (box36647_12_gram586_right.bind (run row36647Orientation.signs 8 0xa210a175716571542154a0838043a0726152a3427041a021327043a87496429676a52195a1759254915471a2a472a3729562a752a452a052a34242517041327074964296927676a572a521a54375a7657465a26571656194925491549562)) = box36647_12_gram590_run0 := by decide +kernel

private def box36647_12_gram590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram590_run0.bind (run row36647Orientation.signs 8 0xa210a175716571542154a0838043a0726152a3427041a021327043a87496429676a52195a1759254915471a2a472a3729562a752a452a052a34242517041327074964296927676a572a521a54375))).map Grid.toRows)
private def box36647_12_gram590_run8 : Option (Grid 11) := box36647_12_gram590_run8Rows.map Grid.ofRows
private theorem box36647_12_gram590_run8_eq : (box36647_12_gram590_run0.bind (run row36647Orientation.signs 8 0xa210a175716571542154a0838043a0726152a3427041a021327043a87496429676a52195a1759254915471a2a472a3729562a752a452a052a34242517041327074964296927676a572a521a54375)) = box36647_12_gram590_run8 := by decide +kernel

private def box36647_12_gram590_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram590_run8.bind (run row36647Orientation.signs 8 0xa210a175716571542154a0838043a0726152a3427041a021327043a87496429676a52195a1759254915471a2a472a3729562a752a452a052a34242517041))).map Grid.toRows)
private def box36647_12_gram590_run16 : Option (Grid 11) := box36647_12_gram590_run16Rows.map Grid.ofRows
private theorem box36647_12_gram590_run16_eq : (box36647_12_gram590_run8.bind (run row36647Orientation.signs 8 0xa210a175716571542154a0838043a0726152a3427041a021327043a87496429676a52195a1759254915471a2a472a3729562a752a452a052a34242517041)) = box36647_12_gram590_run16 := by decide +kernel

private def box36647_12_gram590_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram590_run16.bind (run row36647Orientation.signs 8 0xa210a175716571542154a0838043a0726152a3427041a021327043a87496429676a52195a1759254915471a2a472))).map Grid.toRows)
private def box36647_12_gram590_run24 : Option (Grid 11) := box36647_12_gram590_run24Rows.map Grid.ofRows
private theorem box36647_12_gram590_run24_eq : (box36647_12_gram590_run16.bind (run row36647Orientation.signs 8 0xa210a175716571542154a0838043a0726152a3427041a021327043a87496429676a52195a1759254915471a2a472)) = box36647_12_gram590_run24 := by decide +kernel

private def box36647_12_gram590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram590_run24.bind (run row36647Orientation.signs 8 0xa210a175716571542154a0838043a0726152a3427041a021327043a87496))).map Grid.toRows)
private def box36647_12_gram590_run32 : Option (Grid 11) := box36647_12_gram590_run32Rows.map Grid.ofRows
private theorem box36647_12_gram590_run32_eq : (box36647_12_gram590_run24.bind (run row36647Orientation.signs 8 0xa210a175716571542154a0838043a0726152a3427041a021327043a87496)) = box36647_12_gram590_run32 := by decide +kernel

private def box36647_12_gram590_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram590_run32.bind (run row36647Orientation.signs 7 0xa210a175716571542154a0838043))).map Grid.toRows)
private def box36647_12_gram590_run40 : Option (Grid 11) := box36647_12_gram590_run40Rows.map Grid.ofRows
private theorem box36647_12_gram590_run40_eq : (box36647_12_gram590_run32.bind (run row36647Orientation.signs 7 0xa210a175716571542154a0838043)) = box36647_12_gram590_run40 := by decide +kernel

private theorem box36647_12_gram590_run : box36647_12_gram586_right.bind (run row36647Orientation.signs 47 0xa210a175716571542154a0838043a0726152a3427041a021327043a87496429676a52195a1759254915471a2a472a3729562a752a452a052a34242517041327074964296927676a572a521a54375a7657465a26571656194925491549562) = box36647_12_gram590_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0xa210a175716571542154a0838043a0726152a3427041a021327043a87496429676a52195a1759254915471a2a472a3729562a752a452a052a34242517041327074964296927676a572a521a54375a7657465a26571656194925491549562 box36647_12_gram590_run0_eq (run_from_eq row36647Orientation.signs 8 31 0xa210a175716571542154a0838043a0726152a3427041a021327043a87496429676a52195a1759254915471a2a472a3729562a752a452a052a34242517041327074964296927676a572a521a54375 box36647_12_gram590_run8_eq (run_from_eq row36647Orientation.signs 8 23 0xa210a175716571542154a0838043a0726152a3427041a021327043a87496429676a52195a1759254915471a2a472a3729562a752a452a052a34242517041 box36647_12_gram590_run16_eq (run_from_eq row36647Orientation.signs 8 15 0xa210a175716571542154a0838043a0726152a3427041a021327043a87496429676a52195a1759254915471a2a472 box36647_12_gram590_run24_eq (run_from_eq row36647Orientation.signs 8 7 0xa210a175716571542154a0838043a0726152a3427041a021327043a87496 box36647_12_gram590_run32_eq (box36647_12_gram590_run40_eq)))))

def box36647_12_gram590 : Tree 11 := .close 47 0xa210a175716571542154a0838043a0726152a3427041a021327043a87496429676a52195a1759254915471a2a472a3729562a752a452a052a34242517041327074964296927676a572a521a54375a7657465a26571656194925491549562
private theorem box36647_12_gram590_checked : box36647_12_gram590.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram586_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram590_run (by decide +kernel)

def box36647_12_gram586 : Tree 11 := .split 21 0x429692549562429692549562925495624296925495624296925442969254704242767496429698649564 5 6 (187378836967208) box36647_12_gram587 box36647_12_gram590
private theorem box36647_12_gram586_checked : box36647_12_gram586.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram582_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram586_run box36647_12_gram586_left_eq box36647_12_gram586_right_eq box36647_12_gram587_checked box36647_12_gram590_checked

def box36647_12_gram582 : Tree 11 := .split 4 0x7465865442514051 4 6 (-174951694146126) box36647_12_gram583 box36647_12_gram586
private theorem box36647_12_gram582_checked : box36647_12_gram582.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram560_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram582_run box36647_12_gram582_left_eq box36647_12_gram582_right_eq box36647_12_gram583_checked box36647_12_gram586_checked

def box36647_12_gram560 : Tree 11 := .split 4 0x76a5a75221a5a265 4 5 (25825980293135) box36647_12_gram561 box36647_12_gram582
theorem box36647_12_gram560_checked : box36647_12_gram560.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram484_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram560_run box36647_12_gram560_left_eq box36647_12_gram560_right_eq box36647_12_gram561_checked box36647_12_gram582_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
