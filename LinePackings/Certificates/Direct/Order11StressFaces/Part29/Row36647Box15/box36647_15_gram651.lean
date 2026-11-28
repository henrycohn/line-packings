module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_15_gram651_run : box36647_15_gram633_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram633_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram633_right

private def box36647_15_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram633_right 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram651_left : Option (Grid 11) := box36647_15_gram651_leftRows.map Grid.ofRows
private theorem box36647_15_gram651_left_eq : splitChild? row36647Orientation.signs box36647_15_gram633_right 0 0 4 6 (-188816934543098) false = box36647_15_gram651_left := by decide +kernel

private def box36647_15_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram633_right 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram651_right : Option (Grid 11) := box36647_15_gram651_rightRows.map Grid.ofRows
private theorem box36647_15_gram651_right_eq : splitChild? row36647Orientation.signs box36647_15_gram633_right 0 0 4 6 (-188816934543098) true = box36647_15_gram651_right := by decide +kernel

private def box36647_15_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram651_left.bind (run row36647Orientation.signs 7 0x915485a642a6a496869495646154))).map Grid.toRows)
private def box36647_15_gram652_run0 : Option (Grid 11) := box36647_15_gram652_run0Rows.map Grid.ofRows
private theorem box36647_15_gram652_run0_eq : (box36647_15_gram651_left.bind (run row36647Orientation.signs 7 0x915485a642a6a496869495646154)) = box36647_15_gram652_run0 := by decide +kernel

private theorem box36647_15_gram652_run : box36647_15_gram651_left.bind (run row36647Orientation.signs 7 0x915485a642a6a496869495646154) = box36647_15_gram652_run0 :=
  box36647_15_gram652_run0_eq

private def box36647_15_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram652_run0 0 0 5 6 (163614770055331) false).map Grid.toRows)
private def box36647_15_gram652_left : Option (Grid 11) := box36647_15_gram652_leftRows.map Grid.ofRows
private theorem box36647_15_gram652_left_eq : splitChild? row36647Orientation.signs box36647_15_gram652_run0 0 0 5 6 (163614770055331) false = box36647_15_gram652_left := by decide +kernel

private def box36647_15_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram652_run0 0 0 5 6 (163614770055331) true).map Grid.toRows)
private def box36647_15_gram652_right : Option (Grid 11) := box36647_15_gram652_rightRows.map Grid.ofRows
private theorem box36647_15_gram652_right_eq : splitChild? row36647Orientation.signs box36647_15_gram652_run0 0 0 5 6 (163614770055331) true = box36647_15_gram652_right := by decide +kernel

private def box36647_15_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram652_left.bind (run row36647Orientation.signs 5 0x82a9a964a465a2659854))).map Grid.toRows)
private def box36647_15_gram653_run0 : Option (Grid 11) := box36647_15_gram653_run0Rows.map Grid.ofRows
private theorem box36647_15_gram653_run0_eq : (box36647_15_gram652_left.bind (run row36647Orientation.signs 5 0x82a9a964a465a2659854)) = box36647_15_gram653_run0 := by decide +kernel

private theorem box36647_15_gram653_run : box36647_15_gram652_left.bind (run row36647Orientation.signs 5 0x82a9a964a465a2659854) = box36647_15_gram653_run0 :=
  box36647_15_gram653_run0_eq

private def box36647_15_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram653_run0 0 0 4 5 (23055288560168) false).map Grid.toRows)
private def box36647_15_gram653_left : Option (Grid 11) := box36647_15_gram653_leftRows.map Grid.ofRows
private theorem box36647_15_gram653_left_eq : splitChild? row36647Orientation.signs box36647_15_gram653_run0 0 0 4 5 (23055288560168) false = box36647_15_gram653_left := by decide +kernel

private def box36647_15_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram653_run0 0 0 4 5 (23055288560168) true).map Grid.toRows)
private def box36647_15_gram653_right : Option (Grid 11) := box36647_15_gram653_rightRows.map Grid.ofRows
private theorem box36647_15_gram653_right_eq : splitChild? row36647Orientation.signs box36647_15_gram653_run0 0 0 4 5 (23055288560168) true = box36647_15_gram653_right := by decide +kernel

private def box36647_15_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram653_left.bind (run row36647Orientation.signs 8 0x85a6865450626052506185a621a6a4656194915481548672))).map Grid.toRows)
private def box36647_15_gram654_run0 : Option (Grid 11) := box36647_15_gram654_run0Rows.map Grid.ofRows
private theorem box36647_15_gram654_run0_eq : (box36647_15_gram653_left.bind (run row36647Orientation.signs 8 0x85a6865450626052506185a621a6a4656194915481548672)) = box36647_15_gram654_run0 := by decide +kernel

private def box36647_15_gram654_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram654_run0.bind (run row36647Orientation.signs 4 0x85a6865450626052))).map Grid.toRows)
private def box36647_15_gram654_run8 : Option (Grid 11) := box36647_15_gram654_run8Rows.map Grid.ofRows
private theorem box36647_15_gram654_run8_eq : (box36647_15_gram654_run0.bind (run row36647Orientation.signs 4 0x85a6865450626052)) = box36647_15_gram654_run8 := by decide +kernel

private theorem box36647_15_gram654_run : box36647_15_gram653_left.bind (run row36647Orientation.signs 12 0x85a6865450626052506185a621a6a4656194915481548672) = box36647_15_gram654_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x85a6865450626052506185a621a6a4656194915481548672 box36647_15_gram654_run0_eq (box36647_15_gram654_run8_eq)

private def box36647_15_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram654_run8 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram654_left : Option (Grid 11) := box36647_15_gram654_leftRows.map Grid.ofRows
private theorem box36647_15_gram654_left_eq : splitChild? row36647Orientation.signs box36647_15_gram654_run8 0 0 4 6 (-194956254764688) false = box36647_15_gram654_left := by decide +kernel

private def box36647_15_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram654_run8 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram654_right : Option (Grid 11) := box36647_15_gram654_rightRows.map Grid.ofRows
private theorem box36647_15_gram654_right_eq : splitChild? row36647Orientation.signs box36647_15_gram654_run8 0 0 4 6 (-194956254764688) true = box36647_15_gram654_right := by decide +kernel

private def box36647_15_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram654_left.bind (run row36647Orientation.signs 8 0xa098a065a08450849854605250424081a96190615061905140518120821085a982a9429692768195809521656194a96498547654925491542154506260525061905185a97496a4654265a96495646154))).map Grid.toRows)
private def box36647_15_gram655_run0 : Option (Grid 11) := box36647_15_gram655_run0Rows.map Grid.ofRows
private theorem box36647_15_gram655_run0_eq : (box36647_15_gram654_left.bind (run row36647Orientation.signs 8 0xa098a065a08450849854605250424081a96190615061905140518120821085a982a9429692768195809521656194a96498547654925491542154506260525061905185a97496a4654265a96495646154)) = box36647_15_gram655_run0 := by decide +kernel

private def box36647_15_gram655_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram655_run0.bind (run row36647Orientation.signs 8 0xa098a065a08450849854605250424081a96190615061905140518120821085a982a9429692768195809521656194a96498547654925491542154506260525061))).map Grid.toRows)
private def box36647_15_gram655_run8 : Option (Grid 11) := box36647_15_gram655_run8Rows.map Grid.ofRows
private theorem box36647_15_gram655_run8_eq : (box36647_15_gram655_run0.bind (run row36647Orientation.signs 8 0xa098a065a08450849854605250424081a96190615061905140518120821085a982a9429692768195809521656194a96498547654925491542154506260525061)) = box36647_15_gram655_run8 := by decide +kernel

private def box36647_15_gram655_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram655_run8.bind (run row36647Orientation.signs 8 0xa098a065a08450849854605250424081a96190615061905140518120821085a982a9429692768195809521656194a964))).map Grid.toRows)
private def box36647_15_gram655_run16 : Option (Grid 11) := box36647_15_gram655_run16Rows.map Grid.ofRows
private theorem box36647_15_gram655_run16_eq : (box36647_15_gram655_run8.bind (run row36647Orientation.signs 8 0xa098a065a08450849854605250424081a96190615061905140518120821085a982a9429692768195809521656194a964)) = box36647_15_gram655_run16 := by decide +kernel

private def box36647_15_gram655_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram655_run16.bind (run row36647Orientation.signs 8 0xa098a065a08450849854605250424081a96190615061905140518120821085a9))).map Grid.toRows)
private def box36647_15_gram655_run24 : Option (Grid 11) := box36647_15_gram655_run24Rows.map Grid.ofRows
private theorem box36647_15_gram655_run24_eq : (box36647_15_gram655_run16.bind (run row36647Orientation.signs 8 0xa098a065a08450849854605250424081a96190615061905140518120821085a9)) = box36647_15_gram655_run24 := by decide +kernel

private def box36647_15_gram655_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram655_run24.bind (run row36647Orientation.signs 8 0xa098a065a08450849854605250424081))).map Grid.toRows)
private def box36647_15_gram655_run32 : Option (Grid 11) := box36647_15_gram655_run32Rows.map Grid.ofRows
private theorem box36647_15_gram655_run32_eq : (box36647_15_gram655_run24.bind (run row36647Orientation.signs 8 0xa098a065a08450849854605250424081)) = box36647_15_gram655_run32 := by decide +kernel

private theorem box36647_15_gram655_run : box36647_15_gram654_left.bind (run row36647Orientation.signs 40 0xa098a065a08450849854605250424081a96190615061905140518120821085a982a9429692768195809521656194a96498547654925491542154506260525061905185a97496a4654265a96495646154) = box36647_15_gram655_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0xa098a065a08450849854605250424081a96190615061905140518120821085a982a9429692768195809521656194a96498547654925491542154506260525061905185a97496a4654265a96495646154 box36647_15_gram655_run0_eq (run_from_eq row36647Orientation.signs 8 24 0xa098a065a08450849854605250424081a96190615061905140518120821085a982a9429692768195809521656194a96498547654925491542154506260525061 box36647_15_gram655_run8_eq (run_from_eq row36647Orientation.signs 8 16 0xa098a065a08450849854605250424081a96190615061905140518120821085a982a9429692768195809521656194a964 box36647_15_gram655_run16_eq (run_from_eq row36647Orientation.signs 8 8 0xa098a065a08450849854605250424081a96190615061905140518120821085a9 box36647_15_gram655_run24_eq (box36647_15_gram655_run32_eq))))

def box36647_15_gram655 : Tree 11 := .close 40 0xa098a065a08450849854605250424081a96190615061905140518120821085a982a9429692768195809521656194a96498547654925491542154506260525061905185a97496a4654265a96495646154
private theorem box36647_15_gram655_checked : box36647_15_gram655.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram654_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram655_run (by decide +kernel)

private def box36647_15_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram654_right.bind (run row36647Orientation.signs 8 0x40a84085a065a084508480545042408140518120821085a982a981a68065a96498548654925461546052506185a6a465426521656194956486546154))).map Grid.toRows)
private def box36647_15_gram656_run0 : Option (Grid 11) := box36647_15_gram656_run0Rows.map Grid.ofRows
private theorem box36647_15_gram656_run0_eq : (box36647_15_gram654_right.bind (run row36647Orientation.signs 8 0x40a84085a065a084508480545042408140518120821085a982a981a68065a96498548654925461546052506185a6a465426521656194956486546154)) = box36647_15_gram656_run0 := by decide +kernel

private def box36647_15_gram656_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram656_run0.bind (run row36647Orientation.signs 8 0x40a84085a065a084508480545042408140518120821085a982a981a68065a964985486549254615460525061))).map Grid.toRows)
private def box36647_15_gram656_run8 : Option (Grid 11) := box36647_15_gram656_run8Rows.map Grid.ofRows
private theorem box36647_15_gram656_run8_eq : (box36647_15_gram656_run0.bind (run row36647Orientation.signs 8 0x40a84085a065a084508480545042408140518120821085a982a981a68065a964985486549254615460525061)) = box36647_15_gram656_run8 := by decide +kernel

private def box36647_15_gram656_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram656_run8.bind (run row36647Orientation.signs 8 0x40a84085a065a084508480545042408140518120821085a982a981a6))).map Grid.toRows)
private def box36647_15_gram656_run16 : Option (Grid 11) := box36647_15_gram656_run16Rows.map Grid.ofRows
private theorem box36647_15_gram656_run16_eq : (box36647_15_gram656_run8.bind (run row36647Orientation.signs 8 0x40a84085a065a084508480545042408140518120821085a982a981a6)) = box36647_15_gram656_run16 := by decide +kernel

private def box36647_15_gram656_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram656_run16.bind (run row36647Orientation.signs 6 0x40a84085a065a08450848054))).map Grid.toRows)
private def box36647_15_gram656_run24 : Option (Grid 11) := box36647_15_gram656_run24Rows.map Grid.ofRows
private theorem box36647_15_gram656_run24_eq : (box36647_15_gram656_run16.bind (run row36647Orientation.signs 6 0x40a84085a065a08450848054)) = box36647_15_gram656_run24 := by decide +kernel

private theorem box36647_15_gram656_run : box36647_15_gram654_right.bind (run row36647Orientation.signs 30 0x40a84085a065a084508480545042408140518120821085a982a981a68065a96498548654925461546052506185a6a465426521656194956486546154) = box36647_15_gram656_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x40a84085a065a084508480545042408140518120821085a982a981a68065a96498548654925461546052506185a6a465426521656194956486546154 box36647_15_gram656_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x40a84085a065a084508480545042408140518120821085a982a981a68065a964985486549254615460525061 box36647_15_gram656_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x40a84085a065a084508480545042408140518120821085a982a981a6 box36647_15_gram656_run16_eq (box36647_15_gram656_run24_eq)))

def box36647_15_gram656 : Tree 11 := .close 30 0x40a84085a065a084508480545042408140518120821085a982a981a68065a96498548654925461546052506185a6a465426521656194956486546154
private theorem box36647_15_gram656_checked : box36647_15_gram656.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram654_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram656_run (by decide +kernel)

def box36647_15_gram654 : Tree 11 := .split 12 0x85a6865450626052506185a621a6a4656194915481548672 4 6 (-194956254764688) box36647_15_gram655 box36647_15_gram656
private theorem box36647_15_gram654_checked : box36647_15_gram654.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram653_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram654_run box36647_15_gram654_left_eq box36647_15_gram654_right_eq box36647_15_gram655_checked box36647_15_gram656_checked

private def box36647_15_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram653_right.bind (run row36647Orientation.signs 8 0x9854a96150612165619491548672a06250626052904185a621a6749642656194956481546154))).map Grid.toRows)
private def box36647_15_gram657_run0 : Option (Grid 11) := box36647_15_gram657_run0Rows.map Grid.ofRows
private theorem box36647_15_gram657_run0_eq : (box36647_15_gram653_right.bind (run row36647Orientation.signs 8 0x9854a96150612165619491548672a06250626052904185a621a6749642656194956481546154)) = box36647_15_gram657_run0 := by decide +kernel

private def box36647_15_gram657_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram657_run0.bind (run row36647Orientation.signs 8 0x9854a96150612165619491548672a062506260529041))).map Grid.toRows)
private def box36647_15_gram657_run8 : Option (Grid 11) := box36647_15_gram657_run8Rows.map Grid.ofRows
private theorem box36647_15_gram657_run8_eq : (box36647_15_gram657_run0.bind (run row36647Orientation.signs 8 0x9854a96150612165619491548672a062506260529041)) = box36647_15_gram657_run8 := by decide +kernel

private def box36647_15_gram657_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram657_run8.bind (run row36647Orientation.signs 3 0x9854a9615061))).map Grid.toRows)
private def box36647_15_gram657_run16 : Option (Grid 11) := box36647_15_gram657_run16Rows.map Grid.ofRows
private theorem box36647_15_gram657_run16_eq : (box36647_15_gram657_run8.bind (run row36647Orientation.signs 3 0x9854a9615061)) = box36647_15_gram657_run16 := by decide +kernel

private theorem box36647_15_gram657_run : box36647_15_gram653_right.bind (run row36647Orientation.signs 19 0x9854a96150612165619491548672a06250626052904185a621a6749642656194956481546154) = box36647_15_gram657_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x9854a96150612165619491548672a06250626052904185a621a6749642656194956481546154 box36647_15_gram657_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x9854a96150612165619491548672a062506260529041 box36647_15_gram657_run8_eq (box36647_15_gram657_run16_eq))

private def box36647_15_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram657_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram657_left : Option (Grid 11) := box36647_15_gram657_leftRows.map Grid.ofRows
private theorem box36647_15_gram657_left_eq : splitChild? row36647Orientation.signs box36647_15_gram657_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram657_left := by decide +kernel

private def box36647_15_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram657_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram657_right : Option (Grid 11) := box36647_15_gram657_rightRows.map Grid.ofRows
private theorem box36647_15_gram657_right_eq : splitChild? row36647Orientation.signs box36647_15_gram657_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram657_right := by decide +kernel

private def box36647_15_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram657_left.bind (run row36647Orientation.signs 8 0x40a8a0655084605250424081506140518120821085a982a942969276809581946194a9649854765492549154506260525061905185a974964296a465746542659564765492546154))).map Grid.toRows)
private def box36647_15_gram658_run0 : Option (Grid 11) := box36647_15_gram658_run0Rows.map Grid.ofRows
private theorem box36647_15_gram658_run0_eq : (box36647_15_gram657_left.bind (run row36647Orientation.signs 8 0x40a8a0655084605250424081506140518120821085a982a942969276809581946194a9649854765492549154506260525061905185a974964296a465746542659564765492546154)) = box36647_15_gram658_run0 := by decide +kernel

private def box36647_15_gram658_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram658_run0.bind (run row36647Orientation.signs 8 0x40a8a0655084605250424081506140518120821085a982a942969276809581946194a9649854765492549154506260525061905185a97496))).map Grid.toRows)
private def box36647_15_gram658_run8 : Option (Grid 11) := box36647_15_gram658_run8Rows.map Grid.ofRows
private theorem box36647_15_gram658_run8_eq : (box36647_15_gram658_run0.bind (run row36647Orientation.signs 8 0x40a8a0655084605250424081506140518120821085a982a942969276809581946194a9649854765492549154506260525061905185a97496)) = box36647_15_gram658_run8 := by decide +kernel

private def box36647_15_gram658_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram658_run8.bind (run row36647Orientation.signs 8 0x40a8a0655084605250424081506140518120821085a982a942969276809581946194a96498547654))).map Grid.toRows)
private def box36647_15_gram658_run16 : Option (Grid 11) := box36647_15_gram658_run16Rows.map Grid.ofRows
private theorem box36647_15_gram658_run16_eq : (box36647_15_gram658_run8.bind (run row36647Orientation.signs 8 0x40a8a0655084605250424081506140518120821085a982a942969276809581946194a96498547654)) = box36647_15_gram658_run16 := by decide +kernel

private def box36647_15_gram658_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram658_run16.bind (run row36647Orientation.signs 8 0x40a8a0655084605250424081506140518120821085a982a9))).map Grid.toRows)
private def box36647_15_gram658_run24 : Option (Grid 11) := box36647_15_gram658_run24Rows.map Grid.ofRows
private theorem box36647_15_gram658_run24_eq : (box36647_15_gram658_run16.bind (run row36647Orientation.signs 8 0x40a8a0655084605250424081506140518120821085a982a9)) = box36647_15_gram658_run24 := by decide +kernel

private def box36647_15_gram658_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram658_run24.bind (run row36647Orientation.signs 4 0x40a8a06550846052))).map Grid.toRows)
private def box36647_15_gram658_run32 : Option (Grid 11) := box36647_15_gram658_run32Rows.map Grid.ofRows
private theorem box36647_15_gram658_run32_eq : (box36647_15_gram658_run24.bind (run row36647Orientation.signs 4 0x40a8a06550846052)) = box36647_15_gram658_run32 := by decide +kernel

private theorem box36647_15_gram658_run : box36647_15_gram657_left.bind (run row36647Orientation.signs 36 0x40a8a0655084605250424081506140518120821085a982a942969276809581946194a9649854765492549154506260525061905185a974964296a465746542659564765492546154) = box36647_15_gram658_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x40a8a0655084605250424081506140518120821085a982a942969276809581946194a9649854765492549154506260525061905185a974964296a465746542659564765492546154 box36647_15_gram658_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x40a8a0655084605250424081506140518120821085a982a942969276809581946194a9649854765492549154506260525061905185a97496 box36647_15_gram658_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x40a8a0655084605250424081506140518120821085a982a942969276809581946194a96498547654 box36647_15_gram658_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8a0655084605250424081506140518120821085a982a9 box36647_15_gram658_run24_eq (box36647_15_gram658_run32_eq))))

def box36647_15_gram658 : Tree 11 := .close 36 0x40a8a0655084605250424081506140518120821085a982a942969276809581946194a9649854765492549154506260525061905185a974964296a465746542659564765492546154
private theorem box36647_15_gram658_checked : box36647_15_gram658.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram657_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram658_run (by decide +kernel)

private def box36647_15_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram657_right.bind (run row36647Orientation.signs 8 0xa210a098985421549054805450424081a961a061906140518120821085a982a981a94296a16580659854865492549154615450626052a96185a9426561949564))).map Grid.toRows)
private def box36647_15_gram659_run0 : Option (Grid 11) := box36647_15_gram659_run0Rows.map Grid.ofRows
private theorem box36647_15_gram659_run0_eq : (box36647_15_gram657_right.bind (run row36647Orientation.signs 8 0xa210a098985421549054805450424081a961a061906140518120821085a982a981a94296a16580659854865492549154615450626052a96185a9426561949564)) = box36647_15_gram659_run0 := by decide +kernel

private def box36647_15_gram659_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram659_run0.bind (run row36647Orientation.signs 8 0xa210a098985421549054805450424081a961a061906140518120821085a982a981a94296a16580659854865492549154))).map Grid.toRows)
private def box36647_15_gram659_run8 : Option (Grid 11) := box36647_15_gram659_run8Rows.map Grid.ofRows
private theorem box36647_15_gram659_run8_eq : (box36647_15_gram659_run0.bind (run row36647Orientation.signs 8 0xa210a098985421549054805450424081a961a061906140518120821085a982a981a94296a16580659854865492549154)) = box36647_15_gram659_run8 := by decide +kernel

private def box36647_15_gram659_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram659_run8.bind (run row36647Orientation.signs 8 0xa210a098985421549054805450424081a961a061906140518120821085a982a9))).map Grid.toRows)
private def box36647_15_gram659_run16 : Option (Grid 11) := box36647_15_gram659_run16Rows.map Grid.ofRows
private theorem box36647_15_gram659_run16_eq : (box36647_15_gram659_run8.bind (run row36647Orientation.signs 8 0xa210a098985421549054805450424081a961a061906140518120821085a982a9)) = box36647_15_gram659_run16 := by decide +kernel

private def box36647_15_gram659_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram659_run16.bind (run row36647Orientation.signs 8 0xa210a098985421549054805450424081))).map Grid.toRows)
private def box36647_15_gram659_run24 : Option (Grid 11) := box36647_15_gram659_run24Rows.map Grid.ofRows
private theorem box36647_15_gram659_run24_eq : (box36647_15_gram659_run16.bind (run row36647Orientation.signs 8 0xa210a098985421549054805450424081)) = box36647_15_gram659_run24 := by decide +kernel

private theorem box36647_15_gram659_run : box36647_15_gram657_right.bind (run row36647Orientation.signs 32 0xa210a098985421549054805450424081a961a061906140518120821085a982a981a94296a16580659854865492549154615450626052a96185a9426561949564) = box36647_15_gram659_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0xa210a098985421549054805450424081a961a061906140518120821085a982a981a94296a16580659854865492549154615450626052a96185a9426561949564 box36647_15_gram659_run0_eq (run_from_eq row36647Orientation.signs 8 16 0xa210a098985421549054805450424081a961a061906140518120821085a982a981a94296a16580659854865492549154 box36647_15_gram659_run8_eq (run_from_eq row36647Orientation.signs 8 8 0xa210a098985421549054805450424081a961a061906140518120821085a982a9 box36647_15_gram659_run16_eq (box36647_15_gram659_run24_eq)))

def box36647_15_gram659 : Tree 11 := .close 32 0xa210a098985421549054805450424081a961a061906140518120821085a982a981a94296a16580659854865492549154615450626052a96185a9426561949564
private theorem box36647_15_gram659_checked : box36647_15_gram659.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram657_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram659_run (by decide +kernel)

def box36647_15_gram657 : Tree 11 := .split 19 0x9854a96150612165619491548672a06250626052904185a621a6749642656194956481546154 4 6 (-194956254764688) box36647_15_gram658 box36647_15_gram659
private theorem box36647_15_gram657_checked : box36647_15_gram657.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram653_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram657_run box36647_15_gram657_left_eq box36647_15_gram657_right_eq box36647_15_gram658_checked box36647_15_gram659_checked

def box36647_15_gram653 : Tree 11 := .split 5 0x82a9a964a465a2659854 4 5 (23055288560168) box36647_15_gram654 box36647_15_gram657
private theorem box36647_15_gram653_checked : box36647_15_gram653.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram652_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram653_run box36647_15_gram653_left_eq box36647_15_gram653_right_eq box36647_15_gram654_checked box36647_15_gram657_checked

private def box36647_15_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram652_right.bind (run row36647Orientation.signs 8 0x21a9749642969276765492545062605285a9a96150617496429680956194a9649854765492549154905185a6749686a5a7657465a265426595645062765260525061))).map Grid.toRows)
private def box36647_15_gram660_run0 : Option (Grid 11) := box36647_15_gram660_run0Rows.map Grid.ofRows
private theorem box36647_15_gram660_run0_eq : (box36647_15_gram652_right.bind (run row36647Orientation.signs 8 0x21a9749642969276765492545062605285a9a96150617496429680956194a9649854765492549154905185a6749686a5a7657465a265426595645062765260525061)) = box36647_15_gram660_run0 := by decide +kernel

private def box36647_15_gram660_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram660_run0.bind (run row36647Orientation.signs 8 0x21a9749642969276765492545062605285a9a96150617496429680956194a9649854765492549154905185a6749686a5a765))).map Grid.toRows)
private def box36647_15_gram660_run8 : Option (Grid 11) := box36647_15_gram660_run8Rows.map Grid.ofRows
private theorem box36647_15_gram660_run8_eq : (box36647_15_gram660_run0.bind (run row36647Orientation.signs 8 0x21a9749642969276765492545062605285a9a96150617496429680956194a9649854765492549154905185a6749686a5a765)) = box36647_15_gram660_run8 := by decide +kernel

private def box36647_15_gram660_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram660_run8.bind (run row36647Orientation.signs 8 0x21a9749642969276765492545062605285a9a96150617496429680956194a9649854))).map Grid.toRows)
private def box36647_15_gram660_run16 : Option (Grid 11) := box36647_15_gram660_run16Rows.map Grid.ofRows
private theorem box36647_15_gram660_run16_eq : (box36647_15_gram660_run8.bind (run row36647Orientation.signs 8 0x21a9749642969276765492545062605285a9a96150617496429680956194a9649854)) = box36647_15_gram660_run16 := by decide +kernel

private def box36647_15_gram660_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram660_run16.bind (run row36647Orientation.signs 8 0x21a9749642969276765492545062605285a9))).map Grid.toRows)
private def box36647_15_gram660_run24 : Option (Grid 11) := box36647_15_gram660_run24Rows.map Grid.ofRows
private theorem box36647_15_gram660_run24_eq : (box36647_15_gram660_run16.bind (run row36647Orientation.signs 8 0x21a9749642969276765492545062605285a9)) = box36647_15_gram660_run24 := by decide +kernel

private def box36647_15_gram660_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram660_run24.bind (run row36647Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box36647_15_gram660_run32 : Option (Grid 11) := box36647_15_gram660_run32Rows.map Grid.ofRows
private theorem box36647_15_gram660_run32_eq : (box36647_15_gram660_run24.bind (run row36647Orientation.signs 1 0x21a9)) = box36647_15_gram660_run32 := by decide +kernel

private theorem box36647_15_gram660_run : box36647_15_gram652_right.bind (run row36647Orientation.signs 33 0x21a9749642969276765492545062605285a9a96150617496429680956194a9649854765492549154905185a6749686a5a7657465a265426595645062765260525061) = box36647_15_gram660_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x21a9749642969276765492545062605285a9a96150617496429680956194a9649854765492549154905185a6749686a5a7657465a265426595645062765260525061 box36647_15_gram660_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x21a9749642969276765492545062605285a9a96150617496429680956194a9649854765492549154905185a6749686a5a765 box36647_15_gram660_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x21a9749642969276765492545062605285a9a96150617496429680956194a9649854 box36647_15_gram660_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x21a9749642969276765492545062605285a9 box36647_15_gram660_run24_eq (box36647_15_gram660_run32_eq))))

private def box36647_15_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram660_run32 0 0 4 5 (23055288560168) false).map Grid.toRows)
private def box36647_15_gram660_left : Option (Grid 11) := box36647_15_gram660_leftRows.map Grid.ofRows
private theorem box36647_15_gram660_left_eq : splitChild? row36647Orientation.signs box36647_15_gram660_run32 0 0 4 5 (23055288560168) false = box36647_15_gram660_left := by decide +kernel

private def box36647_15_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram660_run32 0 0 4 5 (23055288560168) true).map Grid.toRows)
private def box36647_15_gram660_right : Option (Grid 11) := box36647_15_gram660_rightRows.map Grid.ofRows
private theorem box36647_15_gram660_right_eq : splitChild? row36647Orientation.signs box36647_15_gram660_run32 0 0 4 5 (23055288560168) true = box36647_15_gram660_right := by decide +kernel

private def box36647_15_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram660_left.bind (run row36647Orientation.signs 8 0x821082a980a990a8a0989276985476549254a982a0728072a062a961a761a0619061706190519041821085a982a974968195426561949564985487547654915481547154615480544051))).map Grid.toRows)
private def box36647_15_gram661_run0 : Option (Grid 11) := box36647_15_gram661_run0Rows.map Grid.ofRows
private theorem box36647_15_gram661_run0_eq : (box36647_15_gram660_left.bind (run row36647Orientation.signs 8 0x821082a980a990a8a0989276985476549254a982a0728072a062a961a761a0619061706190519041821085a982a974968195426561949564985487547654915481547154615480544051)) = box36647_15_gram661_run0 := by decide +kernel

private def box36647_15_gram661_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram661_run0.bind (run row36647Orientation.signs 8 0x821082a980a990a8a0989276985476549254a982a0728072a062a961a761a0619061706190519041821085a982a9749681954265619495649854))).map Grid.toRows)
private def box36647_15_gram661_run8 : Option (Grid 11) := box36647_15_gram661_run8Rows.map Grid.ofRows
private theorem box36647_15_gram661_run8_eq : (box36647_15_gram661_run0.bind (run row36647Orientation.signs 8 0x821082a980a990a8a0989276985476549254a982a0728072a062a961a761a0619061706190519041821085a982a9749681954265619495649854)) = box36647_15_gram661_run8 := by decide +kernel

private def box36647_15_gram661_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram661_run8.bind (run row36647Orientation.signs 8 0x821082a980a990a8a0989276985476549254a982a0728072a062a961a761a06190617061905190418210))).map Grid.toRows)
private def box36647_15_gram661_run16 : Option (Grid 11) := box36647_15_gram661_run16Rows.map Grid.ofRows
private theorem box36647_15_gram661_run16_eq : (box36647_15_gram661_run8.bind (run row36647Orientation.signs 8 0x821082a980a990a8a0989276985476549254a982a0728072a062a961a761a06190617061905190418210)) = box36647_15_gram661_run16 := by decide +kernel

private def box36647_15_gram661_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram661_run16.bind (run row36647Orientation.signs 8 0x821082a980a990a8a0989276985476549254a982a0728072a062))).map Grid.toRows)
private def box36647_15_gram661_run24 : Option (Grid 11) := box36647_15_gram661_run24Rows.map Grid.ofRows
private theorem box36647_15_gram661_run24_eq : (box36647_15_gram661_run16.bind (run row36647Orientation.signs 8 0x821082a980a990a8a0989276985476549254a982a0728072a062)) = box36647_15_gram661_run24 := by decide +kernel

private def box36647_15_gram661_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram661_run24.bind (run row36647Orientation.signs 5 0x821082a980a990a8a098))).map Grid.toRows)
private def box36647_15_gram661_run32 : Option (Grid 11) := box36647_15_gram661_run32Rows.map Grid.ofRows
private theorem box36647_15_gram661_run32_eq : (box36647_15_gram661_run24.bind (run row36647Orientation.signs 5 0x821082a980a990a8a098)) = box36647_15_gram661_run32 := by decide +kernel

private theorem box36647_15_gram661_run : box36647_15_gram660_left.bind (run row36647Orientation.signs 37 0x821082a980a990a8a0989276985476549254a982a0728072a062a961a761a0619061706190519041821085a982a974968195426561949564985487547654915481547154615480544051) = box36647_15_gram661_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x821082a980a990a8a0989276985476549254a982a0728072a062a961a761a0619061706190519041821085a982a974968195426561949564985487547654915481547154615480544051 box36647_15_gram661_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x821082a980a990a8a0989276985476549254a982a0728072a062a961a761a0619061706190519041821085a982a9749681954265619495649854 box36647_15_gram661_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x821082a980a990a8a0989276985476549254a982a0728072a062a961a761a06190617061905190418210 box36647_15_gram661_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x821082a980a990a8a0989276985476549254a982a0728072a062 box36647_15_gram661_run24_eq (box36647_15_gram661_run32_eq))))

def box36647_15_gram661 : Tree 11 := .close 37 0x821082a980a990a8a0989276985476549254a982a0728072a062a961a761a0619061706190519041821085a982a974968195426561949564985487547654915481547154615480544051
private theorem box36647_15_gram661_checked : box36647_15_gram661.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram660_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram661_run (by decide +kernel)

private def box36647_15_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram660_right.bind (run row36647Orientation.signs 8 0xa210a098a175985471542154a083a052a342a961a7619061905185a974964296219580954375a4657465426561949564985476549254915471546154))).map Grid.toRows)
private def box36647_15_gram662_run0 : Option (Grid 11) := box36647_15_gram662_run0Rows.map Grid.ofRows
private theorem box36647_15_gram662_run0_eq : (box36647_15_gram660_right.bind (run row36647Orientation.signs 8 0xa210a098a175985471542154a083a052a342a961a7619061905185a974964296219580954375a4657465426561949564985476549254915471546154)) = box36647_15_gram662_run0 := by decide +kernel

private def box36647_15_gram662_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram662_run0.bind (run row36647Orientation.signs 8 0xa210a098a175985471542154a083a052a342a961a7619061905185a974964296219580954375a46574654265))).map Grid.toRows)
private def box36647_15_gram662_run8 : Option (Grid 11) := box36647_15_gram662_run8Rows.map Grid.ofRows
private theorem box36647_15_gram662_run8_eq : (box36647_15_gram662_run0.bind (run row36647Orientation.signs 8 0xa210a098a175985471542154a083a052a342a961a7619061905185a974964296219580954375a46574654265)) = box36647_15_gram662_run8 := by decide +kernel

private def box36647_15_gram662_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram662_run8.bind (run row36647Orientation.signs 8 0xa210a098a175985471542154a083a052a342a961a7619061905185a9))).map Grid.toRows)
private def box36647_15_gram662_run16 : Option (Grid 11) := box36647_15_gram662_run16Rows.map Grid.ofRows
private theorem box36647_15_gram662_run16_eq : (box36647_15_gram662_run8.bind (run row36647Orientation.signs 8 0xa210a098a175985471542154a083a052a342a961a7619061905185a9)) = box36647_15_gram662_run16 := by decide +kernel

private def box36647_15_gram662_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram662_run16.bind (run row36647Orientation.signs 6 0xa210a098a175985471542154))).map Grid.toRows)
private def box36647_15_gram662_run24 : Option (Grid 11) := box36647_15_gram662_run24Rows.map Grid.ofRows
private theorem box36647_15_gram662_run24_eq : (box36647_15_gram662_run16.bind (run row36647Orientation.signs 6 0xa210a098a175985471542154)) = box36647_15_gram662_run24 := by decide +kernel

private theorem box36647_15_gram662_run : box36647_15_gram660_right.bind (run row36647Orientation.signs 30 0xa210a098a175985471542154a083a052a342a961a7619061905185a974964296219580954375a4657465426561949564985476549254915471546154) = box36647_15_gram662_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0xa210a098a175985471542154a083a052a342a961a7619061905185a974964296219580954375a4657465426561949564985476549254915471546154 box36647_15_gram662_run0_eq (run_from_eq row36647Orientation.signs 8 14 0xa210a098a175985471542154a083a052a342a961a7619061905185a974964296219580954375a46574654265 box36647_15_gram662_run8_eq (run_from_eq row36647Orientation.signs 8 6 0xa210a098a175985471542154a083a052a342a961a7619061905185a9 box36647_15_gram662_run16_eq (box36647_15_gram662_run24_eq)))

def box36647_15_gram662 : Tree 11 := .close 30 0xa210a098a175985471542154a083a052a342a961a7619061905185a974964296219580954375a4657465426561949564985476549254915471546154
private theorem box36647_15_gram662_checked : box36647_15_gram662.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram660_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram662_run (by decide +kernel)

def box36647_15_gram660 : Tree 11 := .split 33 0x21a9749642969276765492545062605285a9a96150617496429680956194a9649854765492549154905185a6749686a5a7657465a265426595645062765260525061 4 5 (23055288560168) box36647_15_gram661 box36647_15_gram662
private theorem box36647_15_gram660_checked : box36647_15_gram660.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram652_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram660_run box36647_15_gram660_left_eq box36647_15_gram660_right_eq box36647_15_gram661_checked box36647_15_gram662_checked

def box36647_15_gram652 : Tree 11 := .split 7 0x915485a642a6a496869495646154 5 6 (163614770055331) box36647_15_gram653 box36647_15_gram660
private theorem box36647_15_gram652_checked : box36647_15_gram652.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram651_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram652_run box36647_15_gram652_left_eq box36647_15_gram652_right_eq box36647_15_gram653_checked box36647_15_gram660_checked

private def box36647_15_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram651_right.bind (run row36647Orientation.signs 3 0x42a6a4659564))).map Grid.toRows)
private def box36647_15_gram663_run0 : Option (Grid 11) := box36647_15_gram663_run0Rows.map Grid.ofRows
private theorem box36647_15_gram663_run0_eq : (box36647_15_gram651_right.bind (run row36647Orientation.signs 3 0x42a6a4659564)) = box36647_15_gram663_run0 := by decide +kernel

private theorem box36647_15_gram663_run : box36647_15_gram651_right.bind (run row36647Orientation.signs 3 0x42a6a4659564) = box36647_15_gram663_run0 :=
  box36647_15_gram663_run0_eq

private def box36647_15_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram663_run0 0 0 5 6 (163614770055331) false).map Grid.toRows)
private def box36647_15_gram663_left : Option (Grid 11) := box36647_15_gram663_leftRows.map Grid.ofRows
private theorem box36647_15_gram663_left_eq : splitChild? row36647Orientation.signs box36647_15_gram663_run0 0 0 5 6 (163614770055331) false = box36647_15_gram663_left := by decide +kernel

private def box36647_15_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram663_run0 0 0 5 6 (163614770055331) true).map Grid.toRows)
private def box36647_15_gram663_right : Option (Grid 11) := box36647_15_gram663_rightRows.map Grid.ofRows
private theorem box36647_15_gram663_right_eq : splitChild? row36647Orientation.signs box36647_15_gram663_run0 0 0 5 6 (163614770055331) true = box36647_15_gram663_right := by decide +kernel

private def box36647_15_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram663_left.bind (run row36647Orientation.signs 6 0x86a4a062605221a5a465a265))).map Grid.toRows)
private def box36647_15_gram664_run0 : Option (Grid 11) := box36647_15_gram664_run0Rows.map Grid.ofRows
private theorem box36647_15_gram664_run0_eq : (box36647_15_gram663_left.bind (run row36647Orientation.signs 6 0x86a4a062605221a5a465a265)) = box36647_15_gram664_run0 := by decide +kernel

private theorem box36647_15_gram664_run : box36647_15_gram663_left.bind (run row36647Orientation.signs 6 0x86a4a062605221a5a465a265) = box36647_15_gram664_run0 :=
  box36647_15_gram664_run0_eq

private def box36647_15_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram664_run0 0 0 4 5 (23055288560168) false).map Grid.toRows)
private def box36647_15_gram664_left : Option (Grid 11) := box36647_15_gram664_leftRows.map Grid.ofRows
private theorem box36647_15_gram664_left_eq : splitChild? row36647Orientation.signs box36647_15_gram664_run0 0 0 4 5 (23055288560168) false = box36647_15_gram664_left := by decide +kernel

private def box36647_15_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram664_run0 0 0 4 5 (23055288560168) true).map Grid.toRows)
private def box36647_15_gram664_right : Option (Grid 11) := box36647_15_gram664_rightRows.map Grid.ofRows
private theorem box36647_15_gram664_right_eq : splitChild? row36647Orientation.signs box36647_15_gram664_run0 0 0 4 5 (23055288560168) true = box36647_15_gram664_right := by decide +kernel

private def box36647_15_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram664_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654904185a686546052405185a68654506185a62165865461546052506185a6619491545062956481546154))).map Grid.toRows)
private def box36647_15_gram665_run0 : Option (Grid 11) := box36647_15_gram665_run0Rows.map Grid.ofRows
private theorem box36647_15_gram665_run0_eq : (box36647_15_gram664_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654904185a686546052405185a68654506185a62165865461546052506185a6619491545062956481546154)) = box36647_15_gram665_run0 := by decide +kernel

private def box36647_15_gram665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram665_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654904185a686546052405185a68654506185a62165865461546052))).map Grid.toRows)
private def box36647_15_gram665_run8 : Option (Grid 11) := box36647_15_gram665_run8Rows.map Grid.ofRows
private theorem box36647_15_gram665_run8_eq : (box36647_15_gram665_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654904185a686546052405185a68654506185a62165865461546052)) = box36647_15_gram665_run8 := by decide +kernel

private def box36647_15_gram665_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram665_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654904185a6865460524051))).map Grid.toRows)
private def box36647_15_gram665_run16 : Option (Grid 11) := box36647_15_gram665_run16Rows.map Grid.ofRows
private theorem box36647_15_gram665_run16_eq : (box36647_15_gram665_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654904185a6865460524051)) = box36647_15_gram665_run16 := by decide +kernel

private def box36647_15_gram665_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram665_run16.bind (run row36647Orientation.signs 5 0x85a6865485a6865485a6))).map Grid.toRows)
private def box36647_15_gram665_run24 : Option (Grid 11) := box36647_15_gram665_run24Rows.map Grid.ofRows
private theorem box36647_15_gram665_run24_eq : (box36647_15_gram665_run16.bind (run row36647Orientation.signs 5 0x85a6865485a6865485a6)) = box36647_15_gram665_run24 := by decide +kernel

private theorem box36647_15_gram665_run : box36647_15_gram664_left.bind (run row36647Orientation.signs 29 0x85a6865485a6865485a6865485a68654904185a686546052405185a68654506185a62165865461546052506185a6619491545062956481546154) = box36647_15_gram665_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x85a6865485a6865485a6865485a68654904185a686546052405185a68654506185a62165865461546052506185a6619491545062956481546154 box36647_15_gram665_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x85a6865485a6865485a6865485a68654904185a686546052405185a68654506185a62165865461546052 box36647_15_gram665_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x85a6865485a6865485a6865485a68654904185a6865460524051 box36647_15_gram665_run16_eq (box36647_15_gram665_run24_eq)))

private def box36647_15_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram665_run24 0 0 4 6 (-182677614321508) false).map Grid.toRows)
private def box36647_15_gram665_left : Option (Grid 11) := box36647_15_gram665_leftRows.map Grid.ofRows
private theorem box36647_15_gram665_left_eq : splitChild? row36647Orientation.signs box36647_15_gram665_run24 0 0 4 6 (-182677614321508) false = box36647_15_gram665_left := by decide +kernel

private def box36647_15_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram665_run24 0 0 4 6 (-182677614321508) true).map Grid.toRows)
private def box36647_15_gram665_right : Option (Grid 11) := box36647_15_gram665_rightRows.map Grid.ofRows
private theorem box36647_15_gram665_right_eq : splitChild? row36647Orientation.signs box36647_15_gram665_run24 0 0 4 6 (-182677614321508) true = box36647_15_gram665_right := by decide +kernel

private def box36647_15_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram665_left.bind (run row36647Orientation.signs 8 0xa0989085a06560845084985486548054605250424081a961906140518120821082a985a681a692768065a964985486547654925491546052506185a67495a4654265a1658694956486546154))).map Grid.toRows)
private def box36647_15_gram666_run0 : Option (Grid 11) := box36647_15_gram666_run0Rows.map Grid.ofRows
private theorem box36647_15_gram666_run0_eq : (box36647_15_gram665_left.bind (run row36647Orientation.signs 8 0xa0989085a06560845084985486548054605250424081a961906140518120821082a985a681a692768065a964985486547654925491546052506185a67495a4654265a1658694956486546154)) = box36647_15_gram666_run0 := by decide +kernel

private def box36647_15_gram666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram666_run0.bind (run row36647Orientation.signs 8 0xa0989085a06560845084985486548054605250424081a961906140518120821082a985a681a692768065a964985486547654925491546052506185a6))).map Grid.toRows)
private def box36647_15_gram666_run8 : Option (Grid 11) := box36647_15_gram666_run8Rows.map Grid.ofRows
private theorem box36647_15_gram666_run8_eq : (box36647_15_gram666_run0.bind (run row36647Orientation.signs 8 0xa0989085a06560845084985486548054605250424081a961906140518120821082a985a681a692768065a964985486547654925491546052506185a6)) = box36647_15_gram666_run8 := by decide +kernel

private def box36647_15_gram666_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram666_run8.bind (run row36647Orientation.signs 8 0xa0989085a06560845084985486548054605250424081a961906140518120821082a985a681a692768065a964))).map Grid.toRows)
private def box36647_15_gram666_run16 : Option (Grid 11) := box36647_15_gram666_run16Rows.map Grid.ofRows
private theorem box36647_15_gram666_run16_eq : (box36647_15_gram666_run8.bind (run row36647Orientation.signs 8 0xa0989085a06560845084985486548054605250424081a961906140518120821082a985a681a692768065a964)) = box36647_15_gram666_run16 := by decide +kernel

private def box36647_15_gram666_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram666_run16.bind (run row36647Orientation.signs 8 0xa0989085a06560845084985486548054605250424081a96190614051))).map Grid.toRows)
private def box36647_15_gram666_run24 : Option (Grid 11) := box36647_15_gram666_run24Rows.map Grid.ofRows
private theorem box36647_15_gram666_run24_eq : (box36647_15_gram666_run16.bind (run row36647Orientation.signs 8 0xa0989085a06560845084985486548054605250424081a96190614051)) = box36647_15_gram666_run24 := by decide +kernel

private def box36647_15_gram666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram666_run24.bind (run row36647Orientation.signs 6 0xa0989085a065608450849854))).map Grid.toRows)
private def box36647_15_gram666_run32 : Option (Grid 11) := box36647_15_gram666_run32Rows.map Grid.ofRows
private theorem box36647_15_gram666_run32_eq : (box36647_15_gram666_run24.bind (run row36647Orientation.signs 6 0xa0989085a065608450849854)) = box36647_15_gram666_run32 := by decide +kernel

private theorem box36647_15_gram666_run : box36647_15_gram665_left.bind (run row36647Orientation.signs 38 0xa0989085a06560845084985486548054605250424081a961906140518120821082a985a681a692768065a964985486547654925491546052506185a67495a4654265a1658694956486546154) = box36647_15_gram666_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0xa0989085a06560845084985486548054605250424081a961906140518120821082a985a681a692768065a964985486547654925491546052506185a67495a4654265a1658694956486546154 box36647_15_gram666_run0_eq (run_from_eq row36647Orientation.signs 8 22 0xa0989085a06560845084985486548054605250424081a961906140518120821082a985a681a692768065a964985486547654925491546052506185a6 box36647_15_gram666_run8_eq (run_from_eq row36647Orientation.signs 8 14 0xa0989085a06560845084985486548054605250424081a961906140518120821082a985a681a692768065a964 box36647_15_gram666_run16_eq (run_from_eq row36647Orientation.signs 8 6 0xa0989085a06560845084985486548054605250424081a96190614051 box36647_15_gram666_run24_eq (box36647_15_gram666_run32_eq))))

def box36647_15_gram666 : Tree 11 := .close 38 0xa0989085a06560845084985486548054605250424081a961906140518120821082a985a681a692768065a964985486547654925491546052506185a67495a4654265a1658694956486546154
private theorem box36647_15_gram666_checked : box36647_15_gram666.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram665_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram666_run (by decide +kernel)

private def box36647_15_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram665_right.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8a964985492548054a0619061506140518041502185a681a6a4654265a1652165956486546154))).map Grid.toRows)
private def box36647_15_gram667_run0 : Option (Grid 11) := box36647_15_gram667_run0Rows.map Grid.ofRows
private theorem box36647_15_gram667_run0_eq : (box36647_15_gram665_right.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8a964985492548054a0619061506140518041502185a681a6a4654265a1652165956486546154)) = box36647_15_gram667_run0 := by decide +kernel

private def box36647_15_gram667_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram667_run0.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8a964985492548054a0619061506140518041502185a6))).map Grid.toRows)
private def box36647_15_gram667_run8 : Option (Grid 11) := box36647_15_gram667_run8Rows.map Grid.ofRows
private theorem box36647_15_gram667_run8_eq : (box36647_15_gram667_run0.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8a964985492548054a0619061506140518041502185a6)) = box36647_15_gram667_run8 := by decide +kernel

private def box36647_15_gram667_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram667_run8.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8a96498549254))).map Grid.toRows)
private def box36647_15_gram667_run16 : Option (Grid 11) := box36647_15_gram667_run16Rows.map Grid.ofRows
private theorem box36647_15_gram667_run16_eq : (box36647_15_gram667_run8.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8a96498549254)) = box36647_15_gram667_run16 := by decide +kernel

private def box36647_15_gram667_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram667_run16.bind (run row36647Orientation.signs 1 0x84a2))).map Grid.toRows)
private def box36647_15_gram667_run24 : Option (Grid 11) := box36647_15_gram667_run24Rows.map Grid.ofRows
private theorem box36647_15_gram667_run24_eq : (box36647_15_gram667_run16.bind (run row36647Orientation.signs 1 0x84a2)) = box36647_15_gram667_run24 := by decide +kernel

private theorem box36647_15_gram667_run : box36647_15_gram665_right.bind (run row36647Orientation.signs 25 0x84a2a4828290821082a990a8a964985492548054a0619061506140518041502185a681a6a4654265a1652165956486546154) = box36647_15_gram667_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x84a2a4828290821082a990a8a964985492548054a0619061506140518041502185a681a6a4654265a1652165956486546154 box36647_15_gram667_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x84a2a4828290821082a990a8a964985492548054a0619061506140518041502185a6 box36647_15_gram667_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x84a2a4828290821082a990a8a96498549254 box36647_15_gram667_run16_eq (box36647_15_gram667_run24_eq)))

def box36647_15_gram667 : Tree 11 := .close 25 0x84a2a4828290821082a990a8a964985492548054a0619061506140518041502185a681a6a4654265a1652165956486546154
private theorem box36647_15_gram667_checked : box36647_15_gram667.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram665_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram667_run (by decide +kernel)

def box36647_15_gram665 : Tree 11 := .split 29 0x85a6865485a6865485a6865485a68654904185a686546052405185a68654506185a62165865461546052506185a6619491545062956481546154 4 6 (-182677614321508) box36647_15_gram666 box36647_15_gram667
private theorem box36647_15_gram665_checked : box36647_15_gram665.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram664_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram665_run box36647_15_gram665_left_eq box36647_15_gram665_right_eq box36647_15_gram666_checked box36647_15_gram667_checked

private def box36647_15_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram664_right.bind (run row36647Orientation.signs 8 0x821082a99854805485a96052a96150619041804181a9a1659854615240515021925491546154215485a6426521656194a9649564915481544251))).map Grid.toRows)
private def box36647_15_gram668_run0 : Option (Grid 11) := box36647_15_gram668_run0Rows.map Grid.ofRows
private theorem box36647_15_gram668_run0_eq : (box36647_15_gram664_right.bind (run row36647Orientation.signs 8 0x821082a99854805485a96052a96150619041804181a9a1659854615240515021925491546154215485a6426521656194a9649564915481544251)) = box36647_15_gram668_run0 := by decide +kernel

private def box36647_15_gram668_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram668_run0.bind (run row36647Orientation.signs 8 0x821082a99854805485a96052a96150619041804181a9a1659854615240515021925491546154215485a6))).map Grid.toRows)
private def box36647_15_gram668_run8 : Option (Grid 11) := box36647_15_gram668_run8Rows.map Grid.ofRows
private theorem box36647_15_gram668_run8_eq : (box36647_15_gram668_run0.bind (run row36647Orientation.signs 8 0x821082a99854805485a96052a96150619041804181a9a1659854615240515021925491546154215485a6)) = box36647_15_gram668_run8 := by decide +kernel

private def box36647_15_gram668_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram668_run8.bind (run row36647Orientation.signs 8 0x821082a99854805485a96052a96150619041804181a9a1659854))).map Grid.toRows)
private def box36647_15_gram668_run16 : Option (Grid 11) := box36647_15_gram668_run16Rows.map Grid.ofRows
private theorem box36647_15_gram668_run16_eq : (box36647_15_gram668_run8.bind (run row36647Orientation.signs 8 0x821082a99854805485a96052a96150619041804181a9a1659854)) = box36647_15_gram668_run16 := by decide +kernel

private def box36647_15_gram668_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram668_run16.bind (run row36647Orientation.signs 5 0x821082a99854805485a9))).map Grid.toRows)
private def box36647_15_gram668_run24 : Option (Grid 11) := box36647_15_gram668_run24Rows.map Grid.ofRows
private theorem box36647_15_gram668_run24_eq : (box36647_15_gram668_run16.bind (run row36647Orientation.signs 5 0x821082a99854805485a9)) = box36647_15_gram668_run24 := by decide +kernel

private theorem box36647_15_gram668_run : box36647_15_gram664_right.bind (run row36647Orientation.signs 29 0x821082a99854805485a96052a96150619041804181a9a1659854615240515021925491546154215485a6426521656194a9649564915481544251) = box36647_15_gram668_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x821082a99854805485a96052a96150619041804181a9a1659854615240515021925491546154215485a6426521656194a9649564915481544251 box36647_15_gram668_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x821082a99854805485a96052a96150619041804181a9a1659854615240515021925491546154215485a6 box36647_15_gram668_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x821082a99854805485a96052a96150619041804181a9a1659854 box36647_15_gram668_run16_eq (box36647_15_gram668_run24_eq)))

private def box36647_15_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram668_run24 0 0 4 6 (-182677614321508) false).map Grid.toRows)
private def box36647_15_gram668_left : Option (Grid 11) := box36647_15_gram668_leftRows.map Grid.ofRows
private theorem box36647_15_gram668_left_eq : splitChild? row36647Orientation.signs box36647_15_gram668_run24 0 0 4 6 (-182677614321508) false = box36647_15_gram668_left := by decide +kernel

private def box36647_15_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram668_run24 0 0 4 6 (-182677614321508) true).map Grid.toRows)
private def box36647_15_gram668_right : Option (Grid 11) := box36647_15_gram668_rightRows.map Grid.ofRows
private theorem box36647_15_gram668_right_eq : splitChild? row36647Orientation.signs box36647_15_gram668_run24 0 0 4 6 (-182677614321508) true = box36647_15_gram668_right := by decide +kernel

private def box36647_15_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram668_left.bind (run row36647Orientation.signs 8 0x8140812082a940a84081a961a0618041812081a6a465a16586946154))).map Grid.toRows)
private def box36647_15_gram669_run0 : Option (Grid 11) := box36647_15_gram669_run0Rows.map Grid.ofRows
private theorem box36647_15_gram669_run0_eq : (box36647_15_gram668_left.bind (run row36647Orientation.signs 8 0x8140812082a940a84081a961a0618041812081a6a465a16586946154)) = box36647_15_gram669_run0 := by decide +kernel

private def box36647_15_gram669_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram669_run0.bind (run row36647Orientation.signs 6 0x8140812082a940a84081a961))).map Grid.toRows)
private def box36647_15_gram669_run8 : Option (Grid 11) := box36647_15_gram669_run8Rows.map Grid.ofRows
private theorem box36647_15_gram669_run8_eq : (box36647_15_gram669_run0.bind (run row36647Orientation.signs 6 0x8140812082a940a84081a961)) = box36647_15_gram669_run8 := by decide +kernel

private theorem box36647_15_gram669_run : box36647_15_gram668_left.bind (run row36647Orientation.signs 14 0x8140812082a940a84081a961a0618041812081a6a465a16586946154) = box36647_15_gram669_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x8140812082a940a84081a961a0618041812081a6a465a16586946154 box36647_15_gram669_run0_eq (box36647_15_gram669_run8_eq)

def box36647_15_gram669 : Tree 11 := .close 14 0x8140812082a940a84081a961a0618041812081a6a465a16586946154
private theorem box36647_15_gram669_checked : box36647_15_gram669.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram668_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram669_run (by decide +kernel)

private def box36647_15_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram668_right.bind (run row36647Orientation.signs 8 0xa210a098a084985490544081a961a061405180415021812085a981a9a465a165216595646154))).map Grid.toRows)
private def box36647_15_gram670_run0 : Option (Grid 11) := box36647_15_gram670_run0Rows.map Grid.ofRows
private theorem box36647_15_gram670_run0_eq : (box36647_15_gram668_right.bind (run row36647Orientation.signs 8 0xa210a098a084985490544081a961a061405180415021812085a981a9a465a165216595646154)) = box36647_15_gram670_run0 := by decide +kernel

private def box36647_15_gram670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram670_run0.bind (run row36647Orientation.signs 8 0xa210a098a084985490544081a961a061405180415021))).map Grid.toRows)
private def box36647_15_gram670_run8 : Option (Grid 11) := box36647_15_gram670_run8Rows.map Grid.ofRows
private theorem box36647_15_gram670_run8_eq : (box36647_15_gram670_run0.bind (run row36647Orientation.signs 8 0xa210a098a084985490544081a961a061405180415021)) = box36647_15_gram670_run8 := by decide +kernel

private def box36647_15_gram670_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram670_run8.bind (run row36647Orientation.signs 3 0xa210a098a084))).map Grid.toRows)
private def box36647_15_gram670_run16 : Option (Grid 11) := box36647_15_gram670_run16Rows.map Grid.ofRows
private theorem box36647_15_gram670_run16_eq : (box36647_15_gram670_run8.bind (run row36647Orientation.signs 3 0xa210a098a084)) = box36647_15_gram670_run16 := by decide +kernel

private theorem box36647_15_gram670_run : box36647_15_gram668_right.bind (run row36647Orientation.signs 19 0xa210a098a084985490544081a961a061405180415021812085a981a9a465a165216595646154) = box36647_15_gram670_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0xa210a098a084985490544081a961a061405180415021812085a981a9a465a165216595646154 box36647_15_gram670_run0_eq (run_from_eq row36647Orientation.signs 8 3 0xa210a098a084985490544081a961a061405180415021 box36647_15_gram670_run8_eq (box36647_15_gram670_run16_eq))

def box36647_15_gram670 : Tree 11 := .close 19 0xa210a098a084985490544081a961a061405180415021812085a981a9a465a165216595646154
private theorem box36647_15_gram670_checked : box36647_15_gram670.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram668_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram670_run (by decide +kernel)

def box36647_15_gram668 : Tree 11 := .split 29 0x821082a99854805485a96052a96150619041804181a9a1659854615240515021925491546154215485a6426521656194a9649564915481544251 4 6 (-182677614321508) box36647_15_gram669 box36647_15_gram670
private theorem box36647_15_gram668_checked : box36647_15_gram668.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram664_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram668_run box36647_15_gram668_left_eq box36647_15_gram668_right_eq box36647_15_gram669_checked box36647_15_gram670_checked

def box36647_15_gram664 : Tree 11 := .split 6 0x86a4a062605221a5a465a265 4 5 (23055288560168) box36647_15_gram665 box36647_15_gram668
private theorem box36647_15_gram664_checked : box36647_15_gram664.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram663_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram664_run box36647_15_gram664_left_eq box36647_15_gram664_right_eq box36647_15_gram665_checked box36647_15_gram668_checked

private def box36647_15_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram663_right.bind (run row36647Orientation.signs 8 0xa96485a6927621a5a465a2659564506276526052))).map Grid.toRows)
private def box36647_15_gram671_run0 : Option (Grid 11) := box36647_15_gram671_run0Rows.map Grid.ofRows
private theorem box36647_15_gram671_run0_eq : (box36647_15_gram663_right.bind (run row36647Orientation.signs 8 0xa96485a6927621a5a465a2659564506276526052)) = box36647_15_gram671_run0 := by decide +kernel

private def box36647_15_gram671_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram671_run0.bind (run row36647Orientation.signs 2 0xa96485a6))).map Grid.toRows)
private def box36647_15_gram671_run8 : Option (Grid 11) := box36647_15_gram671_run8Rows.map Grid.ofRows
private theorem box36647_15_gram671_run8_eq : (box36647_15_gram671_run0.bind (run row36647Orientation.signs 2 0xa96485a6)) = box36647_15_gram671_run8 := by decide +kernel

private theorem box36647_15_gram671_run : box36647_15_gram663_right.bind (run row36647Orientation.signs 10 0xa96485a6927621a5a465a2659564506276526052) = box36647_15_gram671_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa96485a6927621a5a465a2659564506276526052 box36647_15_gram671_run0_eq (box36647_15_gram671_run8_eq)

private def box36647_15_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram671_run8 0 0 4 5 (23055288560168) false).map Grid.toRows)
private def box36647_15_gram671_left : Option (Grid 11) := box36647_15_gram671_leftRows.map Grid.ofRows
private theorem box36647_15_gram671_left_eq : splitChild? row36647Orientation.signs box36647_15_gram671_run8 0 0 4 5 (23055288560168) false = box36647_15_gram671_left := by decide +kernel

private def box36647_15_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram671_run8 0 0 4 5 (23055288560168) true).map Grid.toRows)
private def box36647_15_gram671_right : Option (Grid 11) := box36647_15_gram671_rightRows.map Grid.ofRows
private theorem box36647_15_gram671_right_eq : splitChild? row36647Orientation.signs box36647_15_gram671_run8 0 0 4 5 (23055288560168) true = box36647_15_gram671_right := by decide +kernel

private def box36647_15_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram671_left.bind (run row36647Orientation.signs 8 0x405182a9985450626052905185a950626052a961506161949854925491544265956481546154))).map Grid.toRows)
private def box36647_15_gram672_run0 : Option (Grid 11) := box36647_15_gram672_run0Rows.map Grid.ofRows
private theorem box36647_15_gram672_run0_eq : (box36647_15_gram671_left.bind (run row36647Orientation.signs 8 0x405182a9985450626052905185a950626052a961506161949854925491544265956481546154)) = box36647_15_gram672_run0 := by decide +kernel

private def box36647_15_gram672_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram672_run0.bind (run row36647Orientation.signs 8 0x405182a9985450626052905185a950626052a9615061))).map Grid.toRows)
private def box36647_15_gram672_run8 : Option (Grid 11) := box36647_15_gram672_run8Rows.map Grid.ofRows
private theorem box36647_15_gram672_run8_eq : (box36647_15_gram672_run0.bind (run row36647Orientation.signs 8 0x405182a9985450626052905185a950626052a9615061)) = box36647_15_gram672_run8 := by decide +kernel

private def box36647_15_gram672_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram672_run8.bind (run row36647Orientation.signs 3 0x405182a99854))).map Grid.toRows)
private def box36647_15_gram672_run16 : Option (Grid 11) := box36647_15_gram672_run16Rows.map Grid.ofRows
private theorem box36647_15_gram672_run16_eq : (box36647_15_gram672_run8.bind (run row36647Orientation.signs 3 0x405182a99854)) = box36647_15_gram672_run16 := by decide +kernel

private theorem box36647_15_gram672_run : box36647_15_gram671_left.bind (run row36647Orientation.signs 19 0x405182a9985450626052905185a950626052a961506161949854925491544265956481546154) = box36647_15_gram672_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x405182a9985450626052905185a950626052a961506161949854925491544265956481546154 box36647_15_gram672_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x405182a9985450626052905185a950626052a9615061 box36647_15_gram672_run8_eq (box36647_15_gram672_run16_eq))

private def box36647_15_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram672_run16 0 0 4 6 (-182677614321508) false).map Grid.toRows)
private def box36647_15_gram672_left : Option (Grid 11) := box36647_15_gram672_leftRows.map Grid.ofRows
private theorem box36647_15_gram672_left_eq : splitChild? row36647Orientation.signs box36647_15_gram672_run16 0 0 4 6 (-182677614321508) false = box36647_15_gram672_left := by decide +kernel

private def box36647_15_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram672_run16 0 0 4 6 (-182677614321508) true).map Grid.toRows)
private def box36647_15_gram672_right : Option (Grid 11) := box36647_15_gram672_rightRows.map Grid.ofRows
private theorem box36647_15_gram672_right_eq : splitChild? row36647Orientation.signs box36647_15_gram672_run16 0 0 4 6 (-182677614321508) true = box36647_15_gram672_right := by decide +kernel

private def box36647_15_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram672_left.bind (run row36647Orientation.signs 8 0xa0989085a065a08450849854a982605250424081a961906150618120821085a981958095216595646154))).map Grid.toRows)
private def box36647_15_gram673_run0 : Option (Grid 11) := box36647_15_gram673_run0Rows.map Grid.ofRows
private theorem box36647_15_gram673_run0_eq : (box36647_15_gram672_left.bind (run row36647Orientation.signs 8 0xa0989085a065a08450849854a982605250424081a961906150618120821085a981958095216595646154)) = box36647_15_gram673_run0 := by decide +kernel

private def box36647_15_gram673_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram673_run0.bind (run row36647Orientation.signs 8 0xa0989085a065a08450849854a982605250424081a96190615061))).map Grid.toRows)
private def box36647_15_gram673_run8 : Option (Grid 11) := box36647_15_gram673_run8Rows.map Grid.ofRows
private theorem box36647_15_gram673_run8_eq : (box36647_15_gram673_run0.bind (run row36647Orientation.signs 8 0xa0989085a065a08450849854a982605250424081a96190615061)) = box36647_15_gram673_run8 := by decide +kernel

private def box36647_15_gram673_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram673_run8.bind (run row36647Orientation.signs 5 0xa0989085a065a0845084))).map Grid.toRows)
private def box36647_15_gram673_run16 : Option (Grid 11) := box36647_15_gram673_run16Rows.map Grid.ofRows
private theorem box36647_15_gram673_run16_eq : (box36647_15_gram673_run8.bind (run row36647Orientation.signs 5 0xa0989085a065a0845084)) = box36647_15_gram673_run16 := by decide +kernel

private theorem box36647_15_gram673_run : box36647_15_gram672_left.bind (run row36647Orientation.signs 21 0xa0989085a065a08450849854a982605250424081a961906150618120821085a981958095216595646154) = box36647_15_gram673_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0xa0989085a065a08450849854a982605250424081a961906150618120821085a981958095216595646154 box36647_15_gram673_run0_eq (run_from_eq row36647Orientation.signs 8 5 0xa0989085a065a08450849854a982605250424081a96190615061 box36647_15_gram673_run8_eq (box36647_15_gram673_run16_eq))

def box36647_15_gram673 : Tree 11 := .close 21 0xa0989085a065a08450849854a982605250424081a961906150618120821085a981958095216595646154
private theorem box36647_15_gram673_checked : box36647_15_gram673.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram672_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram673_run (by decide +kernel)

private def box36647_15_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram672_right.bind (run row36647Orientation.signs 8 0xa0989085a065a0845084a96498546052504240815061905180418120821085a981958095a4654265216561949564))).map Grid.toRows)
private def box36647_15_gram674_run0 : Option (Grid 11) := box36647_15_gram674_run0Rows.map Grid.ofRows
private theorem box36647_15_gram674_run0_eq : (box36647_15_gram672_right.bind (run row36647Orientation.signs 8 0xa0989085a065a0845084a96498546052504240815061905180418120821085a981958095a4654265216561949564)) = box36647_15_gram674_run0 := by decide +kernel

private def box36647_15_gram674_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram674_run0.bind (run row36647Orientation.signs 8 0xa0989085a065a0845084a964985460525042408150619051804181208210))).map Grid.toRows)
private def box36647_15_gram674_run8 : Option (Grid 11) := box36647_15_gram674_run8Rows.map Grid.ofRows
private theorem box36647_15_gram674_run8_eq : (box36647_15_gram674_run0.bind (run row36647Orientation.signs 8 0xa0989085a065a0845084a964985460525042408150619051804181208210)) = box36647_15_gram674_run8 := by decide +kernel

private def box36647_15_gram674_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram674_run8.bind (run row36647Orientation.signs 7 0xa0989085a065a0845084a9649854))).map Grid.toRows)
private def box36647_15_gram674_run16 : Option (Grid 11) := box36647_15_gram674_run16Rows.map Grid.ofRows
private theorem box36647_15_gram674_run16_eq : (box36647_15_gram674_run8.bind (run row36647Orientation.signs 7 0xa0989085a065a0845084a9649854)) = box36647_15_gram674_run16 := by decide +kernel

private theorem box36647_15_gram674_run : box36647_15_gram672_right.bind (run row36647Orientation.signs 23 0xa0989085a065a0845084a96498546052504240815061905180418120821085a981958095a4654265216561949564) = box36647_15_gram674_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0xa0989085a065a0845084a96498546052504240815061905180418120821085a981958095a4654265216561949564 box36647_15_gram674_run0_eq (run_from_eq row36647Orientation.signs 8 7 0xa0989085a065a0845084a964985460525042408150619051804181208210 box36647_15_gram674_run8_eq (box36647_15_gram674_run16_eq))

def box36647_15_gram674 : Tree 11 := .close 23 0xa0989085a065a0845084a96498546052504240815061905180418120821085a981958095a4654265216561949564
private theorem box36647_15_gram674_checked : box36647_15_gram674.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram672_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram674_run (by decide +kernel)

def box36647_15_gram672 : Tree 11 := .split 19 0x405182a9985450626052905185a950626052a961506161949854925491544265956481546154 4 6 (-182677614321508) box36647_15_gram673 box36647_15_gram674
private theorem box36647_15_gram672_checked : box36647_15_gram672.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram671_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram672_run box36647_15_gram672_left_eq box36647_15_gram672_right_eq box36647_15_gram673_checked box36647_15_gram674_checked

private def box36647_15_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram671_right.bind (run row36647Orientation.signs 8 0x541040a8a065a08450846052504240814051804150218120821085a982a942968194985492542154805450626052a961405185a942968095619498549254915450626052a961506142519051904185a9a46542652165619495649854915481546154))).map Grid.toRows)
private def box36647_15_gram675_run0 : Option (Grid 11) := box36647_15_gram675_run0Rows.map Grid.ofRows
private theorem box36647_15_gram675_run0_eq : (box36647_15_gram671_right.bind (run row36647Orientation.signs 8 0x541040a8a065a08450846052504240814051804150218120821085a982a942968194985492542154805450626052a961405185a942968095619498549254915450626052a961506142519051904185a9a46542652165619495649854915481546154)) = box36647_15_gram675_run0 := by decide +kernel

private def box36647_15_gram675_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram675_run0.bind (run row36647Orientation.signs 8 0x541040a8a065a08450846052504240814051804150218120821085a982a942968194985492542154805450626052a961405185a942968095619498549254915450626052a961506142519051904185a9a465))).map Grid.toRows)
private def box36647_15_gram675_run8 : Option (Grid 11) := box36647_15_gram675_run8Rows.map Grid.ofRows
private theorem box36647_15_gram675_run8_eq : (box36647_15_gram675_run0.bind (run row36647Orientation.signs 8 0x541040a8a065a08450846052504240814051804150218120821085a982a942968194985492542154805450626052a961405185a942968095619498549254915450626052a961506142519051904185a9a465)) = box36647_15_gram675_run8 := by decide +kernel

private def box36647_15_gram675_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram675_run8.bind (run row36647Orientation.signs 8 0x541040a8a065a08450846052504240814051804150218120821085a982a942968194985492542154805450626052a961405185a94296809561949854925491545062))).map Grid.toRows)
private def box36647_15_gram675_run16 : Option (Grid 11) := box36647_15_gram675_run16Rows.map Grid.ofRows
private theorem box36647_15_gram675_run16_eq : (box36647_15_gram675_run8.bind (run row36647Orientation.signs 8 0x541040a8a065a08450846052504240814051804150218120821085a982a942968194985492542154805450626052a961405185a94296809561949854925491545062)) = box36647_15_gram675_run16 := by decide +kernel

private def box36647_15_gram675_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram675_run16.bind (run row36647Orientation.signs 8 0x541040a8a065a08450846052504240814051804150218120821085a982a942968194985492542154805450626052a9614051))).map Grid.toRows)
private def box36647_15_gram675_run24 : Option (Grid 11) := box36647_15_gram675_run24Rows.map Grid.ofRows
private theorem box36647_15_gram675_run24_eq : (box36647_15_gram675_run16.bind (run row36647Orientation.signs 8 0x541040a8a065a08450846052504240814051804150218120821085a982a942968194985492542154805450626052a9614051)) = box36647_15_gram675_run24 := by decide +kernel

private def box36647_15_gram675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram675_run24.bind (run row36647Orientation.signs 8 0x541040a8a065a08450846052504240814051804150218120821085a982a942968194))).map Grid.toRows)
private def box36647_15_gram675_run32 : Option (Grid 11) := box36647_15_gram675_run32Rows.map Grid.ofRows
private theorem box36647_15_gram675_run32_eq : (box36647_15_gram675_run24.bind (run row36647Orientation.signs 8 0x541040a8a065a08450846052504240814051804150218120821085a982a942968194)) = box36647_15_gram675_run32 := by decide +kernel

private def box36647_15_gram675_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram675_run32.bind (run row36647Orientation.signs 8 0x541040a8a065a08450846052504240814051))).map Grid.toRows)
private def box36647_15_gram675_run40 : Option (Grid 11) := box36647_15_gram675_run40Rows.map Grid.ofRows
private theorem box36647_15_gram675_run40_eq : (box36647_15_gram675_run32.bind (run row36647Orientation.signs 8 0x541040a8a065a08450846052504240814051)) = box36647_15_gram675_run40 := by decide +kernel

private def box36647_15_gram675_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram675_run40.bind (run row36647Orientation.signs 1 0x5410))).map Grid.toRows)
private def box36647_15_gram675_run48 : Option (Grid 11) := box36647_15_gram675_run48Rows.map Grid.ofRows
private theorem box36647_15_gram675_run48_eq : (box36647_15_gram675_run40.bind (run row36647Orientation.signs 1 0x5410)) = box36647_15_gram675_run48 := by decide +kernel

private theorem box36647_15_gram675_run : box36647_15_gram671_right.bind (run row36647Orientation.signs 49 0x541040a8a065a08450846052504240814051804150218120821085a982a942968194985492542154805450626052a961405185a942968095619498549254915450626052a961506142519051904185a9a46542652165619495649854915481546154) = box36647_15_gram675_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x541040a8a065a08450846052504240814051804150218120821085a982a942968194985492542154805450626052a961405185a942968095619498549254915450626052a961506142519051904185a9a46542652165619495649854915481546154 box36647_15_gram675_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x541040a8a065a08450846052504240814051804150218120821085a982a942968194985492542154805450626052a961405185a942968095619498549254915450626052a961506142519051904185a9a465 box36647_15_gram675_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x541040a8a065a08450846052504240814051804150218120821085a982a942968194985492542154805450626052a961405185a94296809561949854925491545062 box36647_15_gram675_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x541040a8a065a08450846052504240814051804150218120821085a982a942968194985492542154805450626052a9614051 box36647_15_gram675_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x541040a8a065a08450846052504240814051804150218120821085a982a942968194 box36647_15_gram675_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x541040a8a065a08450846052504240814051 box36647_15_gram675_run40_eq (box36647_15_gram675_run48_eq))))))

def box36647_15_gram675 : Tree 11 := .close 49 0x541040a8a065a08450846052504240814051804150218120821085a982a942968194985492542154805450626052a961405185a942968095619498549254915450626052a961506142519051904185a9a46542652165619495649854915481546154
private theorem box36647_15_gram675_checked : box36647_15_gram675.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram671_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram675_run (by decide +kernel)

def box36647_15_gram671 : Tree 11 := .split 10 0xa96485a6927621a5a465a2659564506276526052 4 5 (23055288560168) box36647_15_gram672 box36647_15_gram675
private theorem box36647_15_gram671_checked : box36647_15_gram671.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram663_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram671_run box36647_15_gram671_left_eq box36647_15_gram671_right_eq box36647_15_gram672_checked box36647_15_gram675_checked

def box36647_15_gram663 : Tree 11 := .split 3 0x42a6a4659564 5 6 (163614770055331) box36647_15_gram664 box36647_15_gram671
private theorem box36647_15_gram663_checked : box36647_15_gram663.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram651_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram663_run box36647_15_gram663_left_eq box36647_15_gram663_right_eq box36647_15_gram664_checked box36647_15_gram671_checked

def box36647_15_gram651 : Tree 11 := .split 0 0x0 4 6 (-188816934543098) box36647_15_gram652 box36647_15_gram663
theorem box36647_15_gram651_checked : box36647_15_gram651.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram633_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram651_run box36647_15_gram651_left_eq box36647_15_gram651_right_eq box36647_15_gram652_checked box36647_15_gram663_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
