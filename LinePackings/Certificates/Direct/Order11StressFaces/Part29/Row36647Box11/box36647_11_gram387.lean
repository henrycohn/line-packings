module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_11_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram386_left.bind (run row36647Orientation.signs 3 0x9154a4514051))).map Grid.toRows)
private def box36647_11_gram387_run0 : Option (Grid 11) := box36647_11_gram387_run0Rows.map Grid.ofRows
private theorem box36647_11_gram387_run0_eq : (box36647_11_gram386_left.bind (run row36647Orientation.signs 3 0x9154a4514051)) = box36647_11_gram387_run0 := by decide +kernel

private theorem box36647_11_gram387_run : box36647_11_gram386_left.bind (run row36647Orientation.signs 3 0x9154a4514051) = box36647_11_gram387_run0 :=
  box36647_11_gram387_run0_eq

private def box36647_11_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram387_run0 0 0 4 6 (-174423483979418) false).map Grid.toRows)
private def box36647_11_gram387_left : Option (Grid 11) := box36647_11_gram387_leftRows.map Grid.ofRows
private theorem box36647_11_gram387_left_eq : splitChild? row36647Orientation.signs box36647_11_gram387_run0 0 0 4 6 (-174423483979418) false = box36647_11_gram387_left := by decide +kernel

private def box36647_11_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram387_run0 0 0 4 6 (-174423483979418) true).map Grid.toRows)
private def box36647_11_gram387_right : Option (Grid 11) := box36647_11_gram387_rightRows.map Grid.ofRows
private theorem box36647_11_gram387_right_eq : splitChild? row36647Orientation.signs box36647_11_gram387_run0 0 0 4 6 (-174423483979418) true = box36647_11_gram387_right := by decide +kernel

private def box36647_11_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram387_left.bind (run row36647Orientation.signs 6 0x823085a67496429686946194))).map Grid.toRows)
private def box36647_11_gram388_run0 : Option (Grid 11) := box36647_11_gram388_run0Rows.map Grid.ofRows
private theorem box36647_11_gram388_run0_eq : (box36647_11_gram387_left.bind (run row36647Orientation.signs 6 0x823085a67496429686946194)) = box36647_11_gram388_run0 := by decide +kernel

private theorem box36647_11_gram388_run : box36647_11_gram387_left.bind (run row36647Orientation.signs 6 0x823085a67496429686946194) = box36647_11_gram388_run0 :=
  box36647_11_gram388_run0_eq

private def box36647_11_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram388_run0 0 0 5 6 (186899799350856) false).map Grid.toRows)
private def box36647_11_gram388_left : Option (Grid 11) := box36647_11_gram388_leftRows.map Grid.ofRows
private theorem box36647_11_gram388_left_eq : splitChild? row36647Orientation.signs box36647_11_gram388_run0 0 0 5 6 (186899799350856) false = box36647_11_gram388_left := by decide +kernel

private def box36647_11_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram388_run0 0 0 5 6 (186899799350856) true).map Grid.toRows)
private def box36647_11_gram388_right : Option (Grid 11) := box36647_11_gram388_rightRows.map Grid.ofRows
private theorem box36647_11_gram388_right_eq : splitChild? row36647Orientation.signs box36647_11_gram388_run0 0 0 5 6 (186899799350856) true = box36647_11_gram388_right := by decide +kernel

private def box36647_11_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram388_left.bind (run row36647Orientation.signs 8 0x85a67496427676a5a75282a5a765a265))).map Grid.toRows)
private def box36647_11_gram389_run0 : Option (Grid 11) := box36647_11_gram389_run0Rows.map Grid.ofRows
private theorem box36647_11_gram389_run0_eq : (box36647_11_gram388_left.bind (run row36647Orientation.signs 8 0x85a67496427676a5a75282a5a765a265)) = box36647_11_gram389_run0 := by decide +kernel

private theorem box36647_11_gram389_run : box36647_11_gram388_left.bind (run row36647Orientation.signs 8 0x85a67496427676a5a75282a5a765a265) = box36647_11_gram389_run0 :=
  box36647_11_gram389_run0_eq

private def box36647_11_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram389_run0 0 0 4 5 (12231384150709) false).map Grid.toRows)
private def box36647_11_gram389_left : Option (Grid 11) := box36647_11_gram389_leftRows.map Grid.ofRows
private theorem box36647_11_gram389_left_eq : splitChild? row36647Orientation.signs box36647_11_gram389_run0 0 0 4 5 (12231384150709) false = box36647_11_gram389_left := by decide +kernel

private def box36647_11_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram389_run0 0 0 4 5 (12231384150709) true).map Grid.toRows)
private def box36647_11_gram389_right : Option (Grid 11) := box36647_11_gram389_rightRows.map Grid.ofRows
private theorem box36647_11_gram389_right_eq : splitChild? row36647Orientation.signs box36647_11_gram389_run0 0 0 4 5 (12231384150709) true = box36647_11_gram389_right := by decide +kernel

private def box36647_11_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram389_left.bind (run row36647Orientation.signs 8 0x904163726052405180959854905450626052a4514051904185a686a5a17571656194956491545062a05260525041))).map Grid.toRows)
private def box36647_11_gram390_run0 : Option (Grid 11) := box36647_11_gram390_run0Rows.map Grid.ofRows
private theorem box36647_11_gram390_run0_eq : (box36647_11_gram389_left.bind (run row36647Orientation.signs 8 0x904163726052405180959854905450626052a4514051904185a686a5a17571656194956491545062a05260525041)) = box36647_11_gram390_run0 := by decide +kernel

private def box36647_11_gram390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram390_run0.bind (run row36647Orientation.signs 8 0x904163726052405180959854905450626052a4514051904185a686a5a175))).map Grid.toRows)
private def box36647_11_gram390_run8 : Option (Grid 11) := box36647_11_gram390_run8Rows.map Grid.ofRows
private theorem box36647_11_gram390_run8_eq : (box36647_11_gram390_run0.bind (run row36647Orientation.signs 8 0x904163726052405180959854905450626052a4514051904185a686a5a175)) = box36647_11_gram390_run8 := by decide +kernel

private def box36647_11_gram390_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram390_run8.bind (run row36647Orientation.signs 7 0x9041637260524051809598549054))).map Grid.toRows)
private def box36647_11_gram390_run16 : Option (Grid 11) := box36647_11_gram390_run16Rows.map Grid.ofRows
private theorem box36647_11_gram390_run16_eq : (box36647_11_gram390_run8.bind (run row36647Orientation.signs 7 0x9041637260524051809598549054)) = box36647_11_gram390_run16 := by decide +kernel

private theorem box36647_11_gram390_run : box36647_11_gram389_left.bind (run row36647Orientation.signs 23 0x904163726052405180959854905450626052a4514051904185a686a5a17571656194956491545062a05260525041) = box36647_11_gram390_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x904163726052405180959854905450626052a4514051904185a686a5a17571656194956491545062a05260525041 box36647_11_gram390_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x904163726052405180959854905450626052a4514051904185a686a5a175 box36647_11_gram390_run8_eq (box36647_11_gram390_run16_eq))

private def box36647_11_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram390_run16 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram390_left : Option (Grid 11) := box36647_11_gram390_leftRows.map Grid.ofRows
private theorem box36647_11_gram390_left_eq : splitChild? row36647Orientation.signs box36647_11_gram390_run16 0 0 4 6 (-186899799350857) false = box36647_11_gram390_left := by decide +kernel

private def box36647_11_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram390_run16 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram390_right : Option (Grid 11) := box36647_11_gram390_rightRows.map Grid.ofRows
private theorem box36647_11_gram390_right_eq : splitChild? row36647Orientation.signs box36647_11_gram390_run16 0 0 4 6 (-186899799350857) true = box36647_11_gram390_right := by decide +kernel

private def box36647_11_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram390_left.bind (run row36647Orientation.signs 8 0xa982821082a981a6217680956194a96498549254915450626052506185a9a46586946194a964956481546154))).map Grid.toRows)
private def box36647_11_gram391_run0 : Option (Grid 11) := box36647_11_gram391_run0Rows.map Grid.ofRows
private theorem box36647_11_gram391_run0_eq : (box36647_11_gram390_left.bind (run row36647Orientation.signs 8 0xa982821082a981a6217680956194a96498549254915450626052506185a9a46586946194a964956481546154)) = box36647_11_gram391_run0 := by decide +kernel

private def box36647_11_gram391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram391_run0.bind (run row36647Orientation.signs 8 0xa982821082a981a6217680956194a964985492549154506260525061))).map Grid.toRows)
private def box36647_11_gram391_run8 : Option (Grid 11) := box36647_11_gram391_run8Rows.map Grid.ofRows
private theorem box36647_11_gram391_run8_eq : (box36647_11_gram391_run0.bind (run row36647Orientation.signs 8 0xa982821082a981a6217680956194a964985492549154506260525061)) = box36647_11_gram391_run8 := by decide +kernel

private def box36647_11_gram391_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram391_run8.bind (run row36647Orientation.signs 6 0xa982821082a981a621768095))).map Grid.toRows)
private def box36647_11_gram391_run16 : Option (Grid 11) := box36647_11_gram391_run16Rows.map Grid.ofRows
private theorem box36647_11_gram391_run16_eq : (box36647_11_gram391_run8.bind (run row36647Orientation.signs 6 0xa982821082a981a621768095)) = box36647_11_gram391_run16 := by decide +kernel

private theorem box36647_11_gram391_run : box36647_11_gram390_left.bind (run row36647Orientation.signs 22 0xa982821082a981a6217680956194a96498549254915450626052506185a9a46586946194a964956481546154) = box36647_11_gram391_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0xa982821082a981a6217680956194a96498549254915450626052506185a9a46586946194a964956481546154 box36647_11_gram391_run0_eq (run_from_eq row36647Orientation.signs 8 6 0xa982821082a981a6217680956194a964985492549154506260525061 box36647_11_gram391_run8_eq (box36647_11_gram391_run16_eq))

def box36647_11_gram391 : Tree 11 := .close 22 0xa982821082a981a6217680956194a96498549254915450626052506185a9a46586946194a964956481546154
private theorem box36647_11_gram391_checked : box36647_11_gram391.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram390_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram391_run (by decide +kernel)

private def box36647_11_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram390_right.bind (run row36647Orientation.signs 8 0x762121a0a09880959854a083a072a342a0617061327085a943a821766194a9649154905480547061a32185a93176a4654265a96495646154))).map Grid.toRows)
private def box36647_11_gram392_run0 : Option (Grid 11) := box36647_11_gram392_run0Rows.map Grid.ofRows
private theorem box36647_11_gram392_run0_eq : (box36647_11_gram390_right.bind (run row36647Orientation.signs 8 0x762121a0a09880959854a083a072a342a0617061327085a943a821766194a9649154905480547061a32185a93176a4654265a96495646154)) = box36647_11_gram392_run0 := by decide +kernel

private def box36647_11_gram392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram392_run0.bind (run row36647Orientation.signs 8 0x762121a0a09880959854a083a072a342a0617061327085a943a821766194a9649154905480547061))).map Grid.toRows)
private def box36647_11_gram392_run8 : Option (Grid 11) := box36647_11_gram392_run8Rows.map Grid.ofRows
private theorem box36647_11_gram392_run8_eq : (box36647_11_gram392_run0.bind (run row36647Orientation.signs 8 0x762121a0a09880959854a083a072a342a0617061327085a943a821766194a9649154905480547061)) = box36647_11_gram392_run8 := by decide +kernel

private def box36647_11_gram392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram392_run8.bind (run row36647Orientation.signs 8 0x762121a0a09880959854a083a072a342a0617061327085a9))).map Grid.toRows)
private def box36647_11_gram392_run16 : Option (Grid 11) := box36647_11_gram392_run16Rows.map Grid.ofRows
private theorem box36647_11_gram392_run16_eq : (box36647_11_gram392_run8.bind (run row36647Orientation.signs 8 0x762121a0a09880959854a083a072a342a0617061327085a9)) = box36647_11_gram392_run16 := by decide +kernel

private def box36647_11_gram392_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram392_run16.bind (run row36647Orientation.signs 4 0x762121a0a0988095))).map Grid.toRows)
private def box36647_11_gram392_run24 : Option (Grid 11) := box36647_11_gram392_run24Rows.map Grid.ofRows
private theorem box36647_11_gram392_run24_eq : (box36647_11_gram392_run16.bind (run row36647Orientation.signs 4 0x762121a0a0988095)) = box36647_11_gram392_run24 := by decide +kernel

private theorem box36647_11_gram392_run : box36647_11_gram390_right.bind (run row36647Orientation.signs 28 0x762121a0a09880959854a083a072a342a0617061327085a943a821766194a9649154905480547061a32185a93176a4654265a96495646154) = box36647_11_gram392_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x762121a0a09880959854a083a072a342a0617061327085a943a821766194a9649154905480547061a32185a93176a4654265a96495646154 box36647_11_gram392_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x762121a0a09880959854a083a072a342a0617061327085a943a821766194a9649154905480547061 box36647_11_gram392_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x762121a0a09880959854a083a072a342a0617061327085a9 box36647_11_gram392_run16_eq (box36647_11_gram392_run24_eq)))

def box36647_11_gram392 : Tree 11 := .close 28 0x762121a0a09880959854a083a072a342a0617061327085a943a821766194a9649154905480547061a32185a93176a4654265a96495646154
private theorem box36647_11_gram392_checked : box36647_11_gram392.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram390_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram392_run (by decide +kernel)

def box36647_11_gram390 : Tree 11 := .split 23 0x904163726052405180959854905450626052a4514051904185a686a5a17571656194956491545062a05260525041 4 6 (-186899799350857) box36647_11_gram391 box36647_11_gram392
private theorem box36647_11_gram390_checked : box36647_11_gram390.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram389_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram390_run box36647_11_gram390_left_eq box36647_11_gram390_right_eq box36647_11_gram391_checked box36647_11_gram392_checked

private def box36647_11_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram389_right.bind (run row36647Orientation.signs 8 0x98546372506260529154506260529041a47595648154))).map Grid.toRows)
private def box36647_11_gram393_run0 : Option (Grid 11) := box36647_11_gram393_run0Rows.map Grid.ofRows
private theorem box36647_11_gram393_run0_eq : (box36647_11_gram389_right.bind (run row36647Orientation.signs 8 0x98546372506260529154506260529041a47595648154)) = box36647_11_gram393_run0 := by decide +kernel

private def box36647_11_gram393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram393_run0.bind (run row36647Orientation.signs 3 0x985463725062))).map Grid.toRows)
private def box36647_11_gram393_run8 : Option (Grid 11) := box36647_11_gram393_run8Rows.map Grid.ofRows
private theorem box36647_11_gram393_run8_eq : (box36647_11_gram393_run0.bind (run row36647Orientation.signs 3 0x985463725062)) = box36647_11_gram393_run8 := by decide +kernel

private theorem box36647_11_gram393_run : box36647_11_gram389_right.bind (run row36647Orientation.signs 11 0x98546372506260529154506260529041a47595648154) = box36647_11_gram393_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x98546372506260529154506260529041a47595648154 box36647_11_gram393_run0_eq (box36647_11_gram393_run8_eq)

private def box36647_11_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram393_run8 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram393_left : Option (Grid 11) := box36647_11_gram393_leftRows.map Grid.ofRows
private theorem box36647_11_gram393_left_eq : splitChild? row36647Orientation.signs box36647_11_gram393_run8 0 0 4 6 (-186899799350857) false = box36647_11_gram393_left := by decide +kernel

private def box36647_11_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram393_run8 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram393_right : Option (Grid 11) := box36647_11_gram393_rightRows.map Grid.ofRows
private theorem box36647_11_gram393_right_eq : splitChild? row36647Orientation.signs box36647_11_gram393_run8 0 0 4 6 (-186899799350857) true = box36647_11_gram393_right := by decide +kernel

private def box36647_11_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram393_left.bind (run row36647Orientation.signs 8 0x60a550848054a083a0526052a34250424081506140513270812085a982a943a842969276a495819521958095619498549254915450626052a961506190517041a32185a931762176a175a4657465426571656194a96495646354))).map Grid.toRows)
private def box36647_11_gram394_run0 : Option (Grid 11) := box36647_11_gram394_run0Rows.map Grid.ofRows
private theorem box36647_11_gram394_run0_eq : (box36647_11_gram393_left.bind (run row36647Orientation.signs 8 0x60a550848054a083a0526052a34250424081506140513270812085a982a943a842969276a495819521958095619498549254915450626052a961506190517041a32185a931762176a175a4657465426571656194a96495646354)) = box36647_11_gram394_run0 := by decide +kernel

private def box36647_11_gram394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram394_run0.bind (run row36647Orientation.signs 8 0x60a550848054a083a0526052a34250424081506140513270812085a982a943a842969276a495819521958095619498549254915450626052a961506190517041a32185a931762176a175))).map Grid.toRows)
private def box36647_11_gram394_run8 : Option (Grid 11) := box36647_11_gram394_run8Rows.map Grid.ofRows
private theorem box36647_11_gram394_run8_eq : (box36647_11_gram394_run0.bind (run row36647Orientation.signs 8 0x60a550848054a083a0526052a34250424081506140513270812085a982a943a842969276a495819521958095619498549254915450626052a961506190517041a32185a931762176a175)) = box36647_11_gram394_run8 := by decide +kernel

private def box36647_11_gram394_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram394_run8.bind (run row36647Orientation.signs 8 0x60a550848054a083a0526052a34250424081506140513270812085a982a943a842969276a495819521958095619498549254915450626052a961))).map Grid.toRows)
private def box36647_11_gram394_run16 : Option (Grid 11) := box36647_11_gram394_run16Rows.map Grid.ofRows
private theorem box36647_11_gram394_run16_eq : (box36647_11_gram394_run8.bind (run row36647Orientation.signs 8 0x60a550848054a083a0526052a34250424081506140513270812085a982a943a842969276a495819521958095619498549254915450626052a961)) = box36647_11_gram394_run16 := by decide +kernel

private def box36647_11_gram394_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram394_run16.bind (run row36647Orientation.signs 8 0x60a550848054a083a0526052a34250424081506140513270812085a982a943a842969276a49581952195))).map Grid.toRows)
private def box36647_11_gram394_run24 : Option (Grid 11) := box36647_11_gram394_run24Rows.map Grid.ofRows
private theorem box36647_11_gram394_run24_eq : (box36647_11_gram394_run16.bind (run row36647Orientation.signs 8 0x60a550848054a083a0526052a34250424081506140513270812085a982a943a842969276a49581952195)) = box36647_11_gram394_run24 := by decide +kernel

private def box36647_11_gram394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram394_run24.bind (run row36647Orientation.signs 8 0x60a550848054a083a0526052a342504240815061405132708120))).map Grid.toRows)
private def box36647_11_gram394_run32 : Option (Grid 11) := box36647_11_gram394_run32Rows.map Grid.ofRows
private theorem box36647_11_gram394_run32_eq : (box36647_11_gram394_run24.bind (run row36647Orientation.signs 8 0x60a550848054a083a0526052a342504240815061405132708120)) = box36647_11_gram394_run32 := by decide +kernel

private def box36647_11_gram394_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram394_run32.bind (run row36647Orientation.signs 5 0x60a550848054a083a052))).map Grid.toRows)
private def box36647_11_gram394_run40 : Option (Grid 11) := box36647_11_gram394_run40Rows.map Grid.ofRows
private theorem box36647_11_gram394_run40_eq : (box36647_11_gram394_run32.bind (run row36647Orientation.signs 5 0x60a550848054a083a052)) = box36647_11_gram394_run40 := by decide +kernel

private theorem box36647_11_gram394_run : box36647_11_gram393_left.bind (run row36647Orientation.signs 45 0x60a550848054a083a0526052a34250424081506140513270812085a982a943a842969276a495819521958095619498549254915450626052a961506190517041a32185a931762176a175a4657465426571656194a96495646354) = box36647_11_gram394_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x60a550848054a083a0526052a34250424081506140513270812085a982a943a842969276a495819521958095619498549254915450626052a961506190517041a32185a931762176a175a4657465426571656194a96495646354 box36647_11_gram394_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x60a550848054a083a0526052a34250424081506140513270812085a982a943a842969276a495819521958095619498549254915450626052a961506190517041a32185a931762176a175 box36647_11_gram394_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x60a550848054a083a0526052a34250424081506140513270812085a982a943a842969276a495819521958095619498549254915450626052a961 box36647_11_gram394_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x60a550848054a083a0526052a34250424081506140513270812085a982a943a842969276a49581952195 box36647_11_gram394_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x60a550848054a083a0526052a342504240815061405132708120 box36647_11_gram394_run32_eq (box36647_11_gram394_run40_eq)))))

def box36647_11_gram394 : Tree 11 := .close 45 0x60a550848054a083a0526052a34250424081506140513270812085a982a943a842969276a495819521958095619498549254915450626052a961506190517041a32185a931762176a175a4657465426571656194a96495646354
private theorem box36647_11_gram394_checked : box36647_11_gram394.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram393_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram394_run (by decide +kernel)

private def box36647_11_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram393_right.bind (run row36647Orientation.signs 8 0x85a94296925450626052a9615061429621766194a9649254915450626052506195646154))).map Grid.toRows)
private def box36647_11_gram395_run0 : Option (Grid 11) := box36647_11_gram395_run0Rows.map Grid.ofRows
private theorem box36647_11_gram395_run0_eq : (box36647_11_gram393_right.bind (run row36647Orientation.signs 8 0x85a94296925450626052a9615061429621766194a9649254915450626052506195646154)) = box36647_11_gram395_run0 := by decide +kernel

private def box36647_11_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram395_run0.bind (run row36647Orientation.signs 8 0x85a94296925450626052a9615061429621766194))).map Grid.toRows)
private def box36647_11_gram395_run8 : Option (Grid 11) := box36647_11_gram395_run8Rows.map Grid.ofRows
private theorem box36647_11_gram395_run8_eq : (box36647_11_gram395_run0.bind (run row36647Orientation.signs 8 0x85a94296925450626052a9615061429621766194)) = box36647_11_gram395_run8 := by decide +kernel

private def box36647_11_gram395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram395_run8.bind (run row36647Orientation.signs 2 0x85a94296))).map Grid.toRows)
private def box36647_11_gram395_run16 : Option (Grid 11) := box36647_11_gram395_run16Rows.map Grid.ofRows
private theorem box36647_11_gram395_run16_eq : (box36647_11_gram395_run8.bind (run row36647Orientation.signs 2 0x85a94296)) = box36647_11_gram395_run16 := by decide +kernel

private theorem box36647_11_gram395_run : box36647_11_gram393_right.bind (run row36647Orientation.signs 18 0x85a94296925450626052a9615061429621766194a9649254915450626052506195646154) = box36647_11_gram395_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x85a94296925450626052a9615061429621766194a9649254915450626052506195646154 box36647_11_gram395_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x85a94296925450626052a9615061429621766194 box36647_11_gram395_run8_eq (box36647_11_gram395_run16_eq))

private def box36647_11_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram395_run16 0 0 4 5 (18469541836428) false).map Grid.toRows)
private def box36647_11_gram395_left : Option (Grid 11) := box36647_11_gram395_leftRows.map Grid.ofRows
private theorem box36647_11_gram395_left_eq : splitChild? row36647Orientation.signs box36647_11_gram395_run16 0 0 4 5 (18469541836428) false = box36647_11_gram395_left := by decide +kernel

private def box36647_11_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram395_run16 0 0 4 5 (18469541836428) true).map Grid.toRows)
private def box36647_11_gram395_right : Option (Grid 11) := box36647_11_gram395_rightRows.map Grid.ofRows
private theorem box36647_11_gram395_right_eq : splitChild? row36647Orientation.signs box36647_11_gram395_run16 0 0 4 5 (18469541836428) true = box36647_11_gram395_right := by decide +kernel

private def box36647_11_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram395_left.bind (run row36647Orientation.signs 8 0x1054504240814051812082a94296819580959564985492548154905450626052425140515041))).map Grid.toRows)
private def box36647_11_gram396_run0 : Option (Grid 11) := box36647_11_gram396_run0Rows.map Grid.ofRows
private theorem box36647_11_gram396_run0_eq : (box36647_11_gram395_left.bind (run row36647Orientation.signs 8 0x1054504240814051812082a94296819580959564985492548154905450626052425140515041)) = box36647_11_gram396_run0 := by decide +kernel

private def box36647_11_gram396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram396_run0.bind (run row36647Orientation.signs 8 0x1054504240814051812082a942968195809595649854))).map Grid.toRows)
private def box36647_11_gram396_run8 : Option (Grid 11) := box36647_11_gram396_run8Rows.map Grid.ofRows
private theorem box36647_11_gram396_run8_eq : (box36647_11_gram396_run0.bind (run row36647Orientation.signs 8 0x1054504240814051812082a942968195809595649854)) = box36647_11_gram396_run8 := by decide +kernel

private def box36647_11_gram396_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram396_run8.bind (run row36647Orientation.signs 3 0x105450424081))).map Grid.toRows)
private def box36647_11_gram396_run16 : Option (Grid 11) := box36647_11_gram396_run16Rows.map Grid.ofRows
private theorem box36647_11_gram396_run16_eq : (box36647_11_gram396_run8.bind (run row36647Orientation.signs 3 0x105450424081)) = box36647_11_gram396_run16 := by decide +kernel

private theorem box36647_11_gram396_run : box36647_11_gram395_left.bind (run row36647Orientation.signs 19 0x1054504240814051812082a94296819580959564985492548154905450626052425140515041) = box36647_11_gram396_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x1054504240814051812082a94296819580959564985492548154905450626052425140515041 box36647_11_gram396_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x1054504240814051812082a942968195809595649854 box36647_11_gram396_run8_eq (box36647_11_gram396_run16_eq))

def box36647_11_gram396 : Tree 11 := .close 19 0x1054504240814051812082a94296819580959564985492548154905450626052425140515041
private theorem box36647_11_gram396_checked : box36647_11_gram396.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram395_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram396_run (by decide +kernel)

private def box36647_11_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram395_right.bind (run row36647Orientation.signs 8 0xa0989085a065a084508498548054a452605250424081a9615061905140518541812082a94296927681958095619495649854925491548154615442519051))).map Grid.toRows)
private def box36647_11_gram397_run0 : Option (Grid 11) := box36647_11_gram397_run0Rows.map Grid.ofRows
private theorem box36647_11_gram397_run0_eq : (box36647_11_gram395_right.bind (run row36647Orientation.signs 8 0xa0989085a065a084508498548054a452605250424081a9615061905140518541812082a94296927681958095619495649854925491548154615442519051)) = box36647_11_gram397_run0 := by decide +kernel

private def box36647_11_gram397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram397_run0.bind (run row36647Orientation.signs 8 0xa0989085a065a084508498548054a452605250424081a9615061905140518541812082a942969276819580956194))).map Grid.toRows)
private def box36647_11_gram397_run8 : Option (Grid 11) := box36647_11_gram397_run8Rows.map Grid.ofRows
private theorem box36647_11_gram397_run8_eq : (box36647_11_gram397_run0.bind (run row36647Orientation.signs 8 0xa0989085a065a084508498548054a452605250424081a9615061905140518541812082a942969276819580956194)) = box36647_11_gram397_run8 := by decide +kernel

private def box36647_11_gram397_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram397_run8.bind (run row36647Orientation.signs 8 0xa0989085a065a084508498548054a452605250424081a961506190514051))).map Grid.toRows)
private def box36647_11_gram397_run16 : Option (Grid 11) := box36647_11_gram397_run16Rows.map Grid.ofRows
private theorem box36647_11_gram397_run16_eq : (box36647_11_gram397_run8.bind (run row36647Orientation.signs 8 0xa0989085a065a084508498548054a452605250424081a961506190514051)) = box36647_11_gram397_run16 := by decide +kernel

private def box36647_11_gram397_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram397_run16.bind (run row36647Orientation.signs 7 0xa0989085a065a084508498548054))).map Grid.toRows)
private def box36647_11_gram397_run24 : Option (Grid 11) := box36647_11_gram397_run24Rows.map Grid.ofRows
private theorem box36647_11_gram397_run24_eq : (box36647_11_gram397_run16.bind (run row36647Orientation.signs 7 0xa0989085a065a084508498548054)) = box36647_11_gram397_run24 := by decide +kernel

private theorem box36647_11_gram397_run : box36647_11_gram395_right.bind (run row36647Orientation.signs 31 0xa0989085a065a084508498548054a452605250424081a9615061905140518541812082a94296927681958095619495649854925491548154615442519051) = box36647_11_gram397_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0xa0989085a065a084508498548054a452605250424081a9615061905140518541812082a94296927681958095619495649854925491548154615442519051 box36647_11_gram397_run0_eq (run_from_eq row36647Orientation.signs 8 15 0xa0989085a065a084508498548054a452605250424081a9615061905140518541812082a942969276819580956194 box36647_11_gram397_run8_eq (run_from_eq row36647Orientation.signs 8 7 0xa0989085a065a084508498548054a452605250424081a961506190514051 box36647_11_gram397_run16_eq (box36647_11_gram397_run24_eq)))

def box36647_11_gram397 : Tree 11 := .close 31 0xa0989085a065a084508498548054a452605250424081a9615061905140518541812082a94296927681958095619495649854925491548154615442519051
private theorem box36647_11_gram397_checked : box36647_11_gram397.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram395_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram397_run (by decide +kernel)

def box36647_11_gram395 : Tree 11 := .split 18 0x85a94296925450626052a9615061429621766194a9649254915450626052506195646154 4 5 (18469541836428) box36647_11_gram396 box36647_11_gram397
private theorem box36647_11_gram395_checked : box36647_11_gram395.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram393_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram395_run box36647_11_gram395_left_eq box36647_11_gram395_right_eq box36647_11_gram396_checked box36647_11_gram397_checked

def box36647_11_gram393 : Tree 11 := .split 11 0x98546372506260529154506260529041a47595648154 4 6 (-186899799350857) box36647_11_gram394 box36647_11_gram395
private theorem box36647_11_gram393_checked : box36647_11_gram393.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram389_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram393_run box36647_11_gram393_left_eq box36647_11_gram393_right_eq box36647_11_gram394_checked box36647_11_gram395_checked

def box36647_11_gram389 : Tree 11 := .split 8 0x85a67496427676a5a75282a5a765a265 4 5 (12231384150709) box36647_11_gram390 box36647_11_gram393
private theorem box36647_11_gram389_checked : box36647_11_gram389.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram388_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram389_run box36647_11_gram389_left_eq box36647_11_gram389_right_eq box36647_11_gram390_checked box36647_11_gram393_checked

private def box36647_11_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram388_right.bind (run row36647Orientation.signs 8 0xa482823082a74276807686a576a5a4756072a752874232a17041327085a682a674964276317686a576a572a56175a7657465a2654265716563727652))).map Grid.toRows)
private def box36647_11_gram398_run0 : Option (Grid 11) := box36647_11_gram398_run0Rows.map Grid.ofRows
private theorem box36647_11_gram398_run0_eq : (box36647_11_gram388_right.bind (run row36647Orientation.signs 8 0xa482823082a74276807686a576a5a4756072a752874232a17041327085a682a674964276317686a576a572a56175a7657465a2654265716563727652)) = box36647_11_gram398_run0 := by decide +kernel

private def box36647_11_gram398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram398_run0.bind (run row36647Orientation.signs 8 0xa482823082a74276807686a576a5a4756072a752874232a17041327085a682a674964276317686a576a572a5))).map Grid.toRows)
private def box36647_11_gram398_run8 : Option (Grid 11) := box36647_11_gram398_run8Rows.map Grid.ofRows
private theorem box36647_11_gram398_run8_eq : (box36647_11_gram398_run0.bind (run row36647Orientation.signs 8 0xa482823082a74276807686a576a5a4756072a752874232a17041327085a682a674964276317686a576a572a5)) = box36647_11_gram398_run8 := by decide +kernel

private def box36647_11_gram398_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram398_run8.bind (run row36647Orientation.signs 8 0xa482823082a74276807686a576a5a4756072a752874232a170413270))).map Grid.toRows)
private def box36647_11_gram398_run16 : Option (Grid 11) := box36647_11_gram398_run16Rows.map Grid.ofRows
private theorem box36647_11_gram398_run16_eq : (box36647_11_gram398_run8.bind (run row36647Orientation.signs 8 0xa482823082a74276807686a576a5a4756072a752874232a170413270)) = box36647_11_gram398_run16 := by decide +kernel

private def box36647_11_gram398_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram398_run16.bind (run row36647Orientation.signs 6 0xa482823082a74276807686a5))).map Grid.toRows)
private def box36647_11_gram398_run24 : Option (Grid 11) := box36647_11_gram398_run24Rows.map Grid.ofRows
private theorem box36647_11_gram398_run24_eq : (box36647_11_gram398_run16.bind (run row36647Orientation.signs 6 0xa482823082a74276807686a5)) = box36647_11_gram398_run24 := by decide +kernel

private theorem box36647_11_gram398_run : box36647_11_gram388_right.bind (run row36647Orientation.signs 30 0xa482823082a74276807686a576a5a4756072a752874232a17041327085a682a674964276317686a576a572a56175a7657465a2654265716563727652) = box36647_11_gram398_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0xa482823082a74276807686a576a5a4756072a752874232a17041327085a682a674964276317686a576a572a56175a7657465a2654265716563727652 box36647_11_gram398_run0_eq (run_from_eq row36647Orientation.signs 8 14 0xa482823082a74276807686a576a5a4756072a752874232a17041327085a682a674964276317686a576a572a5 box36647_11_gram398_run8_eq (run_from_eq row36647Orientation.signs 8 6 0xa482823082a74276807686a576a5a4756072a752874232a170413270 box36647_11_gram398_run16_eq (box36647_11_gram398_run24_eq)))

def box36647_11_gram398 : Tree 11 := .close 30 0xa482823082a74276807686a576a5a4756072a752874232a17041327085a682a674964276317686a576a572a56175a7657465a2654265716563727652
private theorem box36647_11_gram398_checked : box36647_11_gram398.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram388_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram398_run (by decide +kernel)

def box36647_11_gram388 : Tree 11 := .split 6 0x823085a67496429686946194 5 6 (186899799350856) box36647_11_gram389 box36647_11_gram398
private theorem box36647_11_gram388_checked : box36647_11_gram388.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram387_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram388_run box36647_11_gram388_left_eq box36647_11_gram388_right_eq box36647_11_gram389_checked box36647_11_gram398_checked

private def box36647_11_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram387_right.bind (run row36647Orientation.signs 5 0x42764296749598649564))).map Grid.toRows)
private def box36647_11_gram399_run0 : Option (Grid 11) := box36647_11_gram399_run0Rows.map Grid.ofRows
private theorem box36647_11_gram399_run0_eq : (box36647_11_gram387_right.bind (run row36647Orientation.signs 5 0x42764296749598649564)) = box36647_11_gram399_run0 := by decide +kernel

private theorem box36647_11_gram399_run : box36647_11_gram387_right.bind (run row36647Orientation.signs 5 0x42764296749598649564) = box36647_11_gram399_run0 :=
  box36647_11_gram399_run0_eq

private def box36647_11_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram399_run0 0 0 5 6 (186899799350856) false).map Grid.toRows)
private def box36647_11_gram399_left : Option (Grid 11) := box36647_11_gram399_leftRows.map Grid.ofRows
private theorem box36647_11_gram399_left_eq : splitChild? row36647Orientation.signs box36647_11_gram399_run0 0 0 5 6 (186899799350856) false = box36647_11_gram399_left := by decide +kernel

private def box36647_11_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram399_run0 0 0 5 6 (186899799350856) true).map Grid.toRows)
private def box36647_11_gram399_right : Option (Grid 11) := box36647_11_gram399_rightRows.map Grid.ofRows
private theorem box36647_11_gram399_right_eq : splitChild? row36647Orientation.signs box36647_11_gram399_run0 0 0 5 6 (186899799350856) true = box36647_11_gram399_right := by decide +kernel

private def box36647_11_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram399_left.bind (run row36647Orientation.signs 4 0x76a5a7526152a265))).map Grid.toRows)
private def box36647_11_gram400_run0 : Option (Grid 11) := box36647_11_gram400_run0Rows.map Grid.ofRows
private theorem box36647_11_gram400_run0_eq : (box36647_11_gram399_left.bind (run row36647Orientation.signs 4 0x76a5a7526152a265)) = box36647_11_gram400_run0 := by decide +kernel

private theorem box36647_11_gram400_run : box36647_11_gram399_left.bind (run row36647Orientation.signs 4 0x76a5a7526152a265) = box36647_11_gram400_run0 :=
  box36647_11_gram400_run0_eq

private def box36647_11_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram400_run0 0 0 4 5 (12231384150709) false).map Grid.toRows)
private def box36647_11_gram400_left : Option (Grid 11) := box36647_11_gram400_leftRows.map Grid.ofRows
private theorem box36647_11_gram400_left_eq : splitChild? row36647Orientation.signs box36647_11_gram400_run0 0 0 4 5 (12231384150709) false = box36647_11_gram400_left := by decide +kernel

private def box36647_11_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram400_run0 0 0 4 5 (12231384150709) true).map Grid.toRows)
private def box36647_11_gram400_right : Option (Grid 11) := box36647_11_gram400_rightRows.map Grid.ofRows
private theorem box36647_11_gram400_right_eq : splitChild? row36647Orientation.signs box36647_11_gram400_run0 0 0 4 5 (12231384150709) true = box36647_11_gram400_right := by decide +kernel

private def box36647_11_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram400_left.bind (run row36647Orientation.signs 8 0x506260529854506260524051904185a682a686a4506243a8a46560525041))).map Grid.toRows)
private def box36647_11_gram401_run0 : Option (Grid 11) := box36647_11_gram401_run0Rows.map Grid.ofRows
private theorem box36647_11_gram401_run0_eq : (box36647_11_gram400_left.bind (run row36647Orientation.signs 8 0x506260529854506260524051904185a682a686a4506243a8a46560525041)) = box36647_11_gram401_run0 := by decide +kernel

private def box36647_11_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram401_run0.bind (run row36647Orientation.signs 7 0x5062605298545062605240519041))).map Grid.toRows)
private def box36647_11_gram401_run8 : Option (Grid 11) := box36647_11_gram401_run8Rows.map Grid.ofRows
private theorem box36647_11_gram401_run8_eq : (box36647_11_gram401_run0.bind (run row36647Orientation.signs 7 0x5062605298545062605240519041)) = box36647_11_gram401_run8 := by decide +kernel

private theorem box36647_11_gram401_run : box36647_11_gram400_left.bind (run row36647Orientation.signs 15 0x506260529854506260524051904185a682a686a4506243a8a46560525041) = box36647_11_gram401_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x506260529854506260524051904185a682a686a4506243a8a46560525041 box36647_11_gram401_run0_eq (box36647_11_gram401_run8_eq)

private def box36647_11_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram401_run8 0 0 4 6 (-161947168607979) false).map Grid.toRows)
private def box36647_11_gram401_left : Option (Grid 11) := box36647_11_gram401_leftRows.map Grid.ofRows
private theorem box36647_11_gram401_left_eq : splitChild? row36647Orientation.signs box36647_11_gram401_run8 0 0 4 6 (-161947168607979) false = box36647_11_gram401_left := by decide +kernel

private def box36647_11_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram401_run8 0 0 4 6 (-161947168607979) true).map Grid.toRows)
private def box36647_11_gram401_right : Option (Grid 11) := box36647_11_gram401_rightRows.map Grid.ofRows
private theorem box36647_11_gram401_right_eq : splitChild? row36647Orientation.signs box36647_11_gram401_run8 0 0 4 6 (-161947168607979) true = box36647_11_gram401_right := by decide +kernel

private def box36647_11_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram401_left.bind (run row36647Orientation.signs 8 0xa86286528542823086a5854232a13160821082a9638498548654815431548054438263728542821085a982a9217680956194a964985491548154905485a9a4654265a9649564))).map Grid.toRows)
private def box36647_11_gram402_run0 : Option (Grid 11) := box36647_11_gram402_run0Rows.map Grid.ofRows
private theorem box36647_11_gram402_run0_eq : (box36647_11_gram401_left.bind (run row36647Orientation.signs 8 0xa86286528542823086a5854232a13160821082a9638498548654815431548054438263728542821085a982a9217680956194a964985491548154905485a9a4654265a9649564)) = box36647_11_gram402_run0 := by decide +kernel

private def box36647_11_gram402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram402_run0.bind (run row36647Orientation.signs 8 0xa86286528542823086a5854232a13160821082a9638498548654815431548054438263728542821085a982a9217680956194a9649854))).map Grid.toRows)
private def box36647_11_gram402_run8 : Option (Grid 11) := box36647_11_gram402_run8Rows.map Grid.ofRows
private theorem box36647_11_gram402_run8_eq : (box36647_11_gram402_run0.bind (run row36647Orientation.signs 8 0xa86286528542823086a5854232a13160821082a9638498548654815431548054438263728542821085a982a9217680956194a9649854)) = box36647_11_gram402_run8 := by decide +kernel

private def box36647_11_gram402_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram402_run8.bind (run row36647Orientation.signs 8 0xa86286528542823086a5854232a13160821082a9638498548654815431548054438263728542))).map Grid.toRows)
private def box36647_11_gram402_run16 : Option (Grid 11) := box36647_11_gram402_run16Rows.map Grid.ofRows
private theorem box36647_11_gram402_run16_eq : (box36647_11_gram402_run8.bind (run row36647Orientation.signs 8 0xa86286528542823086a5854232a13160821082a9638498548654815431548054438263728542)) = box36647_11_gram402_run16 := by decide +kernel

private def box36647_11_gram402_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram402_run16.bind (run row36647Orientation.signs 8 0xa86286528542823086a5854232a13160821082a96384))).map Grid.toRows)
private def box36647_11_gram402_run24 : Option (Grid 11) := box36647_11_gram402_run24Rows.map Grid.ofRows
private theorem box36647_11_gram402_run24_eq : (box36647_11_gram402_run16.bind (run row36647Orientation.signs 8 0xa86286528542823086a5854232a13160821082a96384)) = box36647_11_gram402_run24 := by decide +kernel

private def box36647_11_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram402_run24.bind (run row36647Orientation.signs 3 0xa86286528542))).map Grid.toRows)
private def box36647_11_gram402_run32 : Option (Grid 11) := box36647_11_gram402_run32Rows.map Grid.ofRows
private theorem box36647_11_gram402_run32_eq : (box36647_11_gram402_run24.bind (run row36647Orientation.signs 3 0xa86286528542)) = box36647_11_gram402_run32 := by decide +kernel

private theorem box36647_11_gram402_run : box36647_11_gram401_left.bind (run row36647Orientation.signs 35 0xa86286528542823086a5854232a13160821082a9638498548654815431548054438263728542821085a982a9217680956194a964985491548154905485a9a4654265a9649564) = box36647_11_gram402_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0xa86286528542823086a5854232a13160821082a9638498548654815431548054438263728542821085a982a9217680956194a964985491548154905485a9a4654265a9649564 box36647_11_gram402_run0_eq (run_from_eq row36647Orientation.signs 8 19 0xa86286528542823086a5854232a13160821082a9638498548654815431548054438263728542821085a982a9217680956194a9649854 box36647_11_gram402_run8_eq (run_from_eq row36647Orientation.signs 8 11 0xa86286528542823086a5854232a13160821082a9638498548654815431548054438263728542 box36647_11_gram402_run16_eq (run_from_eq row36647Orientation.signs 8 3 0xa86286528542823086a5854232a13160821082a96384 box36647_11_gram402_run24_eq (box36647_11_gram402_run32_eq))))

def box36647_11_gram402 : Tree 11 := .close 35 0xa86286528542823086a5854232a13160821082a9638498548654815431548054438263728542821085a982a9217680956194a964985491548154905485a9a4654265a9649564
private theorem box36647_11_gram402_checked : box36647_11_gram402.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram401_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram402_run (by decide +kernel)

private def box36647_11_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram401_right.bind (run row36647Orientation.signs 8 0xa482823032a1316063848054637261526052504242103176806586a461948254915471542154405285a982a97495a4654265a96495646154))).map Grid.toRows)
private def box36647_11_gram403_run0 : Option (Grid 11) := box36647_11_gram403_run0Rows.map Grid.ofRows
private theorem box36647_11_gram403_run0_eq : (box36647_11_gram401_right.bind (run row36647Orientation.signs 8 0xa482823032a1316063848054637261526052504242103176806586a461948254915471542154405285a982a97495a4654265a96495646154)) = box36647_11_gram403_run0 := by decide +kernel

private def box36647_11_gram403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram403_run0.bind (run row36647Orientation.signs 8 0xa482823032a1316063848054637261526052504242103176806586a4619482549154715421544052))).map Grid.toRows)
private def box36647_11_gram403_run8 : Option (Grid 11) := box36647_11_gram403_run8Rows.map Grid.ofRows
private theorem box36647_11_gram403_run8_eq : (box36647_11_gram403_run0.bind (run row36647Orientation.signs 8 0xa482823032a1316063848054637261526052504242103176806586a4619482549154715421544052)) = box36647_11_gram403_run8 := by decide +kernel

private def box36647_11_gram403_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram403_run8.bind (run row36647Orientation.signs 8 0xa482823032a1316063848054637261526052504242103176))).map Grid.toRows)
private def box36647_11_gram403_run16 : Option (Grid 11) := box36647_11_gram403_run16Rows.map Grid.ofRows
private theorem box36647_11_gram403_run16_eq : (box36647_11_gram403_run8.bind (run row36647Orientation.signs 8 0xa482823032a1316063848054637261526052504242103176)) = box36647_11_gram403_run16 := by decide +kernel

private def box36647_11_gram403_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram403_run16.bind (run row36647Orientation.signs 4 0xa482823032a13160))).map Grid.toRows)
private def box36647_11_gram403_run24 : Option (Grid 11) := box36647_11_gram403_run24Rows.map Grid.ofRows
private theorem box36647_11_gram403_run24_eq : (box36647_11_gram403_run16.bind (run row36647Orientation.signs 4 0xa482823032a13160)) = box36647_11_gram403_run24 := by decide +kernel

private theorem box36647_11_gram403_run : box36647_11_gram401_right.bind (run row36647Orientation.signs 28 0xa482823032a1316063848054637261526052504242103176806586a461948254915471542154405285a982a97495a4654265a96495646154) = box36647_11_gram403_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0xa482823032a1316063848054637261526052504242103176806586a461948254915471542154405285a982a97495a4654265a96495646154 box36647_11_gram403_run0_eq (run_from_eq row36647Orientation.signs 8 12 0xa482823032a1316063848054637261526052504242103176806586a4619482549154715421544052 box36647_11_gram403_run8_eq (run_from_eq row36647Orientation.signs 8 4 0xa482823032a1316063848054637261526052504242103176 box36647_11_gram403_run16_eq (box36647_11_gram403_run24_eq)))

def box36647_11_gram403 : Tree 11 := .close 28 0xa482823032a1316063848054637261526052504242103176806586a461948254915471542154405285a982a97495a4654265a96495646154
private theorem box36647_11_gram403_checked : box36647_11_gram403.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram401_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram403_run (by decide +kernel)

def box36647_11_gram401 : Tree 11 := .split 15 0x506260529854506260524051904185a682a686a4506243a8a46560525041 4 6 (-161947168607979) box36647_11_gram402 box36647_11_gram403
private theorem box36647_11_gram401_checked : box36647_11_gram401.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram400_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram401_run box36647_11_gram401_left_eq box36647_11_gram401_right_eq box36647_11_gram402_checked box36647_11_gram403_checked

private def box36647_11_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram400_right.bind (run row36647Orientation.signs 8 0x9154a0625062605242512176a4656194956491548154506260525041))).map Grid.toRows)
private def box36647_11_gram404_run0 : Option (Grid 11) := box36647_11_gram404_run0Rows.map Grid.ofRows
private theorem box36647_11_gram404_run0_eq : (box36647_11_gram400_right.bind (run row36647Orientation.signs 8 0x9154a0625062605242512176a4656194956491548154506260525041)) = box36647_11_gram404_run0 := by decide +kernel

private def box36647_11_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram404_run0.bind (run row36647Orientation.signs 6 0x9154a0625062605242512176))).map Grid.toRows)
private def box36647_11_gram404_run8 : Option (Grid 11) := box36647_11_gram404_run8Rows.map Grid.ofRows
private theorem box36647_11_gram404_run8_eq : (box36647_11_gram404_run0.bind (run row36647Orientation.signs 6 0x9154a0625062605242512176)) = box36647_11_gram404_run8 := by decide +kernel

private theorem box36647_11_gram404_run : box36647_11_gram400_right.bind (run row36647Orientation.signs 14 0x9154a0625062605242512176a4656194956491548154506260525041) = box36647_11_gram404_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x9154a0625062605242512176a4656194956491548154506260525041 box36647_11_gram404_run0_eq (box36647_11_gram404_run8_eq)

private def box36647_11_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram404_run8 0 0 4 6 (-161947168607979) false).map Grid.toRows)
private def box36647_11_gram404_left : Option (Grid 11) := box36647_11_gram404_leftRows.map Grid.ofRows
private theorem box36647_11_gram404_left_eq : splitChild? row36647Orientation.signs box36647_11_gram404_run8 0 0 4 6 (-161947168607979) false = box36647_11_gram404_left := by decide +kernel

private def box36647_11_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram404_run8 0 0 4 6 (-161947168607979) true).map Grid.toRows)
private def box36647_11_gram404_right : Option (Grid 11) := box36647_11_gram404_rightRows.map Grid.ofRows
private theorem box36647_11_gram404_right_eq : splitChild? row36647Orientation.signs box36647_11_gram404_run8 0 0 4 6 (-161947168607979) true = box36647_11_gram404_right := by decide +kernel

private def box36647_11_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram404_left.bind (run row36647Orientation.signs 8 0x42968095925485a9429621656194a964985492549154905185a985a682a6a4658694a96498649564))).map Grid.toRows)
private def box36647_11_gram405_run0 : Option (Grid 11) := box36647_11_gram405_run0Rows.map Grid.ofRows
private theorem box36647_11_gram405_run0_eq : (box36647_11_gram404_left.bind (run row36647Orientation.signs 8 0x42968095925485a9429621656194a964985492549154905185a985a682a6a4658694a96498649564)) = box36647_11_gram405_run0 := by decide +kernel

private def box36647_11_gram405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram405_run0.bind (run row36647Orientation.signs 8 0x42968095925485a9429621656194a9649854925491549051))).map Grid.toRows)
private def box36647_11_gram405_run8 : Option (Grid 11) := box36647_11_gram405_run8Rows.map Grid.ofRows
private theorem box36647_11_gram405_run8_eq : (box36647_11_gram405_run0.bind (run row36647Orientation.signs 8 0x42968095925485a9429621656194a9649854925491549051)) = box36647_11_gram405_run8 := by decide +kernel

private def box36647_11_gram405_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram405_run8.bind (run row36647Orientation.signs 4 0x42968095925485a9))).map Grid.toRows)
private def box36647_11_gram405_run16 : Option (Grid 11) := box36647_11_gram405_run16Rows.map Grid.ofRows
private theorem box36647_11_gram405_run16_eq : (box36647_11_gram405_run8.bind (run row36647Orientation.signs 4 0x42968095925485a9)) = box36647_11_gram405_run16 := by decide +kernel

private theorem box36647_11_gram405_run : box36647_11_gram404_left.bind (run row36647Orientation.signs 20 0x42968095925485a9429621656194a964985492549154905185a985a682a6a4658694a96498649564) = box36647_11_gram405_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x42968095925485a9429621656194a964985492549154905185a985a682a6a4658694a96498649564 box36647_11_gram405_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x42968095925485a9429621656194a9649854925491549051 box36647_11_gram405_run8_eq (box36647_11_gram405_run16_eq))

private def box36647_11_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram405_run16 0 0 4 5 (18469541836428) false).map Grid.toRows)
private def box36647_11_gram405_left : Option (Grid 11) := box36647_11_gram405_leftRows.map Grid.ofRows
private theorem box36647_11_gram405_left_eq : splitChild? row36647Orientation.signs box36647_11_gram405_run16 0 0 4 5 (18469541836428) false = box36647_11_gram405_left := by decide +kernel

private def box36647_11_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram405_run16 0 0 4 5 (18469541836428) true).map Grid.toRows)
private def box36647_11_gram405_right : Option (Grid 11) := box36647_11_gram405_rightRows.map Grid.ofRows
private theorem box36647_11_gram405_right_eq : splitChild? row36647Orientation.signs box36647_11_gram405_run16 0 0 4 5 (18469541836428) true = box36647_11_gram405_right := by decide +kernel

private def box36647_11_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram405_left.bind (run row36647Orientation.signs 8 0xa210a09880959054a083a342a0619051502121544382821085a982a943a88195a4654265216561949564985491548154805450626052425140515041))).map Grid.toRows)
private def box36647_11_gram406_run0 : Option (Grid 11) := box36647_11_gram406_run0Rows.map Grid.ofRows
private theorem box36647_11_gram406_run0_eq : (box36647_11_gram405_left.bind (run row36647Orientation.signs 8 0xa210a09880959054a083a342a0619051502121544382821085a982a943a88195a4654265216561949564985491548154805450626052425140515041)) = box36647_11_gram406_run0 := by decide +kernel

private def box36647_11_gram406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram406_run0.bind (run row36647Orientation.signs 8 0xa210a09880959054a083a342a0619051502121544382821085a982a943a88195a46542652165619495649854))).map Grid.toRows)
private def box36647_11_gram406_run8 : Option (Grid 11) := box36647_11_gram406_run8Rows.map Grid.ofRows
private theorem box36647_11_gram406_run8_eq : (box36647_11_gram406_run0.bind (run row36647Orientation.signs 8 0xa210a09880959054a083a342a0619051502121544382821085a982a943a88195a46542652165619495649854)) = box36647_11_gram406_run8 := by decide +kernel

private def box36647_11_gram406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram406_run8.bind (run row36647Orientation.signs 8 0xa210a09880959054a083a342a0619051502121544382821085a982a9))).map Grid.toRows)
private def box36647_11_gram406_run16 : Option (Grid 11) := box36647_11_gram406_run16Rows.map Grid.ofRows
private theorem box36647_11_gram406_run16_eq : (box36647_11_gram406_run8.bind (run row36647Orientation.signs 8 0xa210a09880959054a083a342a0619051502121544382821085a982a9)) = box36647_11_gram406_run16 := by decide +kernel

private def box36647_11_gram406_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram406_run16.bind (run row36647Orientation.signs 6 0xa210a09880959054a083a342))).map Grid.toRows)
private def box36647_11_gram406_run24 : Option (Grid 11) := box36647_11_gram406_run24Rows.map Grid.ofRows
private theorem box36647_11_gram406_run24_eq : (box36647_11_gram406_run16.bind (run row36647Orientation.signs 6 0xa210a09880959054a083a342)) = box36647_11_gram406_run24 := by decide +kernel

private theorem box36647_11_gram406_run : box36647_11_gram405_left.bind (run row36647Orientation.signs 30 0xa210a09880959054a083a342a0619051502121544382821085a982a943a88195a4654265216561949564985491548154805450626052425140515041) = box36647_11_gram406_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0xa210a09880959054a083a342a0619051502121544382821085a982a943a88195a4654265216561949564985491548154805450626052425140515041 box36647_11_gram406_run0_eq (run_from_eq row36647Orientation.signs 8 14 0xa210a09880959054a083a342a0619051502121544382821085a982a943a88195a46542652165619495649854 box36647_11_gram406_run8_eq (run_from_eq row36647Orientation.signs 8 6 0xa210a09880959054a083a342a0619051502121544382821085a982a9 box36647_11_gram406_run16_eq (box36647_11_gram406_run24_eq)))

def box36647_11_gram406 : Tree 11 := .close 30 0xa210a09880959054a083a342a0619051502121544382821085a982a943a88195a4654265216561949564985491548154805450626052425140515041
private theorem box36647_11_gram406_checked : box36647_11_gram406.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram405_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram406_run (by decide +kernel)

private def box36647_11_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram405_right.bind (run row36647Orientation.signs 8 0x9820821082a98195809590859854925490544051502185a9a96495642154a4524251))).map Grid.toRows)
private def box36647_11_gram407_run0 : Option (Grid 11) := box36647_11_gram407_run0Rows.map Grid.ofRows
private theorem box36647_11_gram407_run0_eq : (box36647_11_gram405_right.bind (run row36647Orientation.signs 8 0x9820821082a98195809590859854925490544051502185a9a96495642154a4524251)) = box36647_11_gram407_run0 := by decide +kernel

private def box36647_11_gram407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram407_run0.bind (run row36647Orientation.signs 8 0x9820821082a9819580959085985492549054))).map Grid.toRows)
private def box36647_11_gram407_run8 : Option (Grid 11) := box36647_11_gram407_run8Rows.map Grid.ofRows
private theorem box36647_11_gram407_run8_eq : (box36647_11_gram407_run0.bind (run row36647Orientation.signs 8 0x9820821082a9819580959085985492549054)) = box36647_11_gram407_run8 := by decide +kernel

private def box36647_11_gram407_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram407_run8.bind (run row36647Orientation.signs 1 0x9820))).map Grid.toRows)
private def box36647_11_gram407_run16 : Option (Grid 11) := box36647_11_gram407_run16Rows.map Grid.ofRows
private theorem box36647_11_gram407_run16_eq : (box36647_11_gram407_run8.bind (run row36647Orientation.signs 1 0x9820)) = box36647_11_gram407_run16 := by decide +kernel

private theorem box36647_11_gram407_run : box36647_11_gram405_right.bind (run row36647Orientation.signs 17 0x9820821082a98195809590859854925490544051502185a9a96495642154a4524251) = box36647_11_gram407_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x9820821082a98195809590859854925490544051502185a9a96495642154a4524251 box36647_11_gram407_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x9820821082a9819580959085985492549054 box36647_11_gram407_run8_eq (box36647_11_gram407_run16_eq))

def box36647_11_gram407 : Tree 11 := .close 17 0x9820821082a98195809590859854925490544051502185a9a96495642154a4524251
private theorem box36647_11_gram407_checked : box36647_11_gram407.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram405_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram407_run (by decide +kernel)

def box36647_11_gram405 : Tree 11 := .split 20 0x42968095925485a9429621656194a964985492549154905185a985a682a6a4658694a96498649564 4 5 (18469541836428) box36647_11_gram406 box36647_11_gram407
private theorem box36647_11_gram405_checked : box36647_11_gram405.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram404_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram405_run box36647_11_gram405_left_eq box36647_11_gram405_right_eq box36647_11_gram406_checked box36647_11_gram407_checked

private def box36647_11_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram404_right.bind (run row36647Orientation.signs 8 0x90a2a982a961904192409820821082a981a990a840a8985490548054a0836152a342a9614051a021502185a943a880959854215490546152a96190514051a321312085a921656194a96498549254915461528542504282a982a6a465426521656194a96498649564))).map Grid.toRows)
private def box36647_11_gram408_run0 : Option (Grid 11) := box36647_11_gram408_run0Rows.map Grid.ofRows
private theorem box36647_11_gram408_run0_eq : (box36647_11_gram404_right.bind (run row36647Orientation.signs 8 0x90a2a982a961904192409820821082a981a990a840a8985490548054a0836152a342a9614051a021502185a943a880959854215490546152a96190514051a321312085a921656194a96498549254915461528542504282a982a6a465426521656194a96498649564)) = box36647_11_gram408_run0 := by decide +kernel

private def box36647_11_gram408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram408_run0.bind (run row36647Orientation.signs 8 0x90a2a982a961904192409820821082a981a990a840a8985490548054a0836152a342a9614051a021502185a943a880959854215490546152a96190514051a321312085a921656194a96498549254915461528542504282a9))).map Grid.toRows)
private def box36647_11_gram408_run8 : Option (Grid 11) := box36647_11_gram408_run8Rows.map Grid.ofRows
private theorem box36647_11_gram408_run8_eq : (box36647_11_gram408_run0.bind (run row36647Orientation.signs 8 0x90a2a982a961904192409820821082a981a990a840a8985490548054a0836152a342a9614051a021502185a943a880959854215490546152a96190514051a321312085a921656194a96498549254915461528542504282a9)) = box36647_11_gram408_run8 := by decide +kernel

private def box36647_11_gram408_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram408_run8.bind (run row36647Orientation.signs 8 0x90a2a982a961904192409820821082a981a990a840a8985490548054a0836152a342a9614051a021502185a943a880959854215490546152a96190514051a321312085a921656194))).map Grid.toRows)
private def box36647_11_gram408_run16 : Option (Grid 11) := box36647_11_gram408_run16Rows.map Grid.ofRows
private theorem box36647_11_gram408_run16_eq : (box36647_11_gram408_run8.bind (run row36647Orientation.signs 8 0x90a2a982a961904192409820821082a981a990a840a8985490548054a0836152a342a9614051a021502185a943a880959854215490546152a96190514051a321312085a921656194)) = box36647_11_gram408_run16 := by decide +kernel

private def box36647_11_gram408_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram408_run16.bind (run row36647Orientation.signs 8 0x90a2a982a961904192409820821082a981a990a840a8985490548054a0836152a342a9614051a021502185a943a880959854215490546152))).map Grid.toRows)
private def box36647_11_gram408_run24 : Option (Grid 11) := box36647_11_gram408_run24Rows.map Grid.ofRows
private theorem box36647_11_gram408_run24_eq : (box36647_11_gram408_run16.bind (run row36647Orientation.signs 8 0x90a2a982a961904192409820821082a981a990a840a8985490548054a0836152a342a9614051a021502185a943a880959854215490546152)) = box36647_11_gram408_run24 := by decide +kernel

private def box36647_11_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram408_run24.bind (run row36647Orientation.signs 8 0x90a2a982a961904192409820821082a981a990a840a8985490548054a0836152a342a9614051a021))).map Grid.toRows)
private def box36647_11_gram408_run32 : Option (Grid 11) := box36647_11_gram408_run32Rows.map Grid.ofRows
private theorem box36647_11_gram408_run32_eq : (box36647_11_gram408_run24.bind (run row36647Orientation.signs 8 0x90a2a982a961904192409820821082a981a990a840a8985490548054a0836152a342a9614051a021)) = box36647_11_gram408_run32 := by decide +kernel

private def box36647_11_gram408_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram408_run32.bind (run row36647Orientation.signs 8 0x90a2a982a961904192409820821082a981a990a840a89854))).map Grid.toRows)
private def box36647_11_gram408_run40 : Option (Grid 11) := box36647_11_gram408_run40Rows.map Grid.ofRows
private theorem box36647_11_gram408_run40_eq : (box36647_11_gram408_run32.bind (run row36647Orientation.signs 8 0x90a2a982a961904192409820821082a981a990a840a89854)) = box36647_11_gram408_run40 := by decide +kernel

private def box36647_11_gram408_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram408_run40.bind (run row36647Orientation.signs 4 0x90a2a982a9619041))).map Grid.toRows)
private def box36647_11_gram408_run48 : Option (Grid 11) := box36647_11_gram408_run48Rows.map Grid.ofRows
private theorem box36647_11_gram408_run48_eq : (box36647_11_gram408_run40.bind (run row36647Orientation.signs 4 0x90a2a982a9619041)) = box36647_11_gram408_run48 := by decide +kernel

private theorem box36647_11_gram408_run : box36647_11_gram404_right.bind (run row36647Orientation.signs 52 0x90a2a982a961904192409820821082a981a990a840a8985490548054a0836152a342a9614051a021502185a943a880959854215490546152a96190514051a321312085a921656194a96498549254915461528542504282a982a6a465426521656194a96498649564) = box36647_11_gram408_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x90a2a982a961904192409820821082a981a990a840a8985490548054a0836152a342a9614051a021502185a943a880959854215490546152a96190514051a321312085a921656194a96498549254915461528542504282a982a6a465426521656194a96498649564 box36647_11_gram408_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x90a2a982a961904192409820821082a981a990a840a8985490548054a0836152a342a9614051a021502185a943a880959854215490546152a96190514051a321312085a921656194a96498549254915461528542504282a9 box36647_11_gram408_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x90a2a982a961904192409820821082a981a990a840a8985490548054a0836152a342a9614051a021502185a943a880959854215490546152a96190514051a321312085a921656194 box36647_11_gram408_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x90a2a982a961904192409820821082a981a990a840a8985490548054a0836152a342a9614051a021502185a943a880959854215490546152 box36647_11_gram408_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x90a2a982a961904192409820821082a981a990a840a8985490548054a0836152a342a9614051a021 box36647_11_gram408_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x90a2a982a961904192409820821082a981a990a840a89854 box36647_11_gram408_run40_eq (box36647_11_gram408_run48_eq))))))

def box36647_11_gram408 : Tree 11 := .close 52 0x90a2a982a961904192409820821082a981a990a840a8985490548054a0836152a342a9614051a021502185a943a880959854215490546152a96190514051a321312085a921656194a96498549254915461528542504282a982a6a465426521656194a96498649564
private theorem box36647_11_gram408_checked : box36647_11_gram408.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram404_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram408_run (by decide +kernel)

def box36647_11_gram404 : Tree 11 := .split 14 0x9154a0625062605242512176a4656194956491548154506260525041 4 6 (-161947168607979) box36647_11_gram405 box36647_11_gram408
private theorem box36647_11_gram404_checked : box36647_11_gram404.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram400_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram404_run box36647_11_gram404_left_eq box36647_11_gram404_right_eq box36647_11_gram405_checked box36647_11_gram408_checked

def box36647_11_gram400 : Tree 11 := .split 4 0x76a5a7526152a265 4 5 (12231384150709) box36647_11_gram401 box36647_11_gram404
private theorem box36647_11_gram400_checked : box36647_11_gram400.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram399_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram400_run box36647_11_gram400_left_eq box36647_11_gram400_right_eq box36647_11_gram401_checked box36647_11_gram404_checked

private def box36647_11_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram399_right.bind (run row36647Orientation.signs 8 0x43a8506261524051a321607250627041317621a5a175716563726072615240517041327021a5a1757165a0625062615242766072704174969576927676a521a5a475a175617571a2a75282a676a572a521a5a7657465a265))).map Grid.toRows)
private def box36647_11_gram409_run0 : Option (Grid 11) := box36647_11_gram409_run0Rows.map Grid.ofRows
private theorem box36647_11_gram409_run0_eq : (box36647_11_gram399_right.bind (run row36647Orientation.signs 8 0x43a8506261524051a321607250627041317621a5a175716563726072615240517041327021a5a1757165a0625062615242766072704174969576927676a521a5a475a175617571a2a75282a676a572a521a5a7657465a265)) = box36647_11_gram409_run0 := by decide +kernel

private def box36647_11_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram409_run0.bind (run row36647Orientation.signs 8 0x43a8506261524051a321607250627041317621a5a175716563726072615240517041327021a5a1757165a0625062615242766072704174969576927676a521a5a475a175617571a2))).map Grid.toRows)
private def box36647_11_gram409_run8 : Option (Grid 11) := box36647_11_gram409_run8Rows.map Grid.ofRows
private theorem box36647_11_gram409_run8_eq : (box36647_11_gram409_run0.bind (run row36647Orientation.signs 8 0x43a8506261524051a321607250627041317621a5a175716563726072615240517041327021a5a1757165a0625062615242766072704174969576927676a521a5a475a175617571a2)) = box36647_11_gram409_run8 := by decide +kernel

private def box36647_11_gram409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram409_run8.bind (run row36647Orientation.signs 8 0x43a8506261524051a321607250627041317621a5a175716563726072615240517041327021a5a1757165a062506261524276607270417496))).map Grid.toRows)
private def box36647_11_gram409_run16 : Option (Grid 11) := box36647_11_gram409_run16Rows.map Grid.ofRows
private theorem box36647_11_gram409_run16_eq : (box36647_11_gram409_run8.bind (run row36647Orientation.signs 8 0x43a8506261524051a321607250627041317621a5a175716563726072615240517041327021a5a1757165a062506261524276607270417496)) = box36647_11_gram409_run16 := by decide +kernel

private def box36647_11_gram409_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram409_run16.bind (run row36647Orientation.signs 8 0x43a8506261524051a321607250627041317621a5a175716563726072615240517041327021a5a175))).map Grid.toRows)
private def box36647_11_gram409_run24 : Option (Grid 11) := box36647_11_gram409_run24Rows.map Grid.ofRows
private theorem box36647_11_gram409_run24_eq : (box36647_11_gram409_run16.bind (run row36647Orientation.signs 8 0x43a8506261524051a321607250627041317621a5a175716563726072615240517041327021a5a175)) = box36647_11_gram409_run24 := by decide +kernel

private def box36647_11_gram409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram409_run24.bind (run row36647Orientation.signs 8 0x43a8506261524051a321607250627041317621a5a1757165))).map Grid.toRows)
private def box36647_11_gram409_run32 : Option (Grid 11) := box36647_11_gram409_run32Rows.map Grid.ofRows
private theorem box36647_11_gram409_run32_eq : (box36647_11_gram409_run24.bind (run row36647Orientation.signs 8 0x43a8506261524051a321607250627041317621a5a1757165)) = box36647_11_gram409_run32 := by decide +kernel

private def box36647_11_gram409_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram409_run32.bind (run row36647Orientation.signs 4 0x43a8506261524051))).map Grid.toRows)
private def box36647_11_gram409_run40 : Option (Grid 11) := box36647_11_gram409_run40Rows.map Grid.ofRows
private theorem box36647_11_gram409_run40_eq : (box36647_11_gram409_run32.bind (run row36647Orientation.signs 4 0x43a8506261524051)) = box36647_11_gram409_run40 := by decide +kernel

private theorem box36647_11_gram409_run : box36647_11_gram399_right.bind (run row36647Orientation.signs 44 0x43a8506261524051a321607250627041317621a5a175716563726072615240517041327021a5a1757165a0625062615242766072704174969576927676a521a5a475a175617571a2a75282a676a572a521a5a7657465a265) = box36647_11_gram409_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x43a8506261524051a321607250627041317621a5a175716563726072615240517041327021a5a1757165a0625062615242766072704174969576927676a521a5a475a175617571a2a75282a676a572a521a5a7657465a265 box36647_11_gram409_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x43a8506261524051a321607250627041317621a5a175716563726072615240517041327021a5a1757165a0625062615242766072704174969576927676a521a5a475a175617571a2 box36647_11_gram409_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x43a8506261524051a321607250627041317621a5a175716563726072615240517041327021a5a1757165a062506261524276607270417496 box36647_11_gram409_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x43a8506261524051a321607250627041317621a5a175716563726072615240517041327021a5a175 box36647_11_gram409_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x43a8506261524051a321607250627041317621a5a1757165 box36647_11_gram409_run32_eq (box36647_11_gram409_run40_eq)))))

private def box36647_11_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram409_run40 0 0 4 5 (12231384150709) false).map Grid.toRows)
private def box36647_11_gram409_left : Option (Grid 11) := box36647_11_gram409_leftRows.map Grid.ofRows
private theorem box36647_11_gram409_left_eq : splitChild? row36647Orientation.signs box36647_11_gram409_run40 0 0 4 5 (12231384150709) false = box36647_11_gram409_left := by decide +kernel

private def box36647_11_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram409_run40 0 0 4 5 (12231384150709) true).map Grid.toRows)
private def box36647_11_gram409_right : Option (Grid 11) := box36647_11_gram409_rightRows.map Grid.ofRows
private theorem box36647_11_gram409_right_eq : splitChild? row36647Orientation.signs box36647_11_gram409_run40 0 0 4 5 (12231384150709) true = box36647_11_gram409_right := by decide +kernel

private def box36647_11_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram409_left.bind (run row36647Orientation.signs 8 0x421042a840a882a780a782a6a083706380438672a372a0726052874263a1a3617041403182303120421043a88043637232a1a0614051a321327043a8317621a5a175a465716561949154506260525041))).map Grid.toRows)
private def box36647_11_gram410_run0 : Option (Grid 11) := box36647_11_gram410_run0Rows.map Grid.ofRows
private theorem box36647_11_gram410_run0_eq : (box36647_11_gram409_left.bind (run row36647Orientation.signs 8 0x421042a840a882a780a782a6a083706380438672a372a0726052874263a1a3617041403182303120421043a88043637232a1a0614051a321327043a8317621a5a175a465716561949154506260525041)) = box36647_11_gram410_run0 := by decide +kernel

private def box36647_11_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram410_run0.bind (run row36647Orientation.signs 8 0x421042a840a882a780a782a6a083706380438672a372a0726052874263a1a3617041403182303120421043a88043637232a1a0614051a321327043a8317621a5))).map Grid.toRows)
private def box36647_11_gram410_run8 : Option (Grid 11) := box36647_11_gram410_run8Rows.map Grid.ofRows
private theorem box36647_11_gram410_run8_eq : (box36647_11_gram410_run0.bind (run row36647Orientation.signs 8 0x421042a840a882a780a782a6a083706380438672a372a0726052874263a1a3617041403182303120421043a88043637232a1a0614051a321327043a8317621a5)) = box36647_11_gram410_run8 := by decide +kernel

private def box36647_11_gram410_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram410_run8.bind (run row36647Orientation.signs 8 0x421042a840a882a780a782a6a083706380438672a372a0726052874263a1a3617041403182303120421043a880436372))).map Grid.toRows)
private def box36647_11_gram410_run16 : Option (Grid 11) := box36647_11_gram410_run16Rows.map Grid.ofRows
private theorem box36647_11_gram410_run16_eq : (box36647_11_gram410_run8.bind (run row36647Orientation.signs 8 0x421042a840a882a780a782a6a083706380438672a372a0726052874263a1a3617041403182303120421043a880436372)) = box36647_11_gram410_run16 := by decide +kernel

private def box36647_11_gram410_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram410_run16.bind (run row36647Orientation.signs 8 0x421042a840a882a780a782a6a083706380438672a372a0726052874263a1a361))).map Grid.toRows)
private def box36647_11_gram410_run24 : Option (Grid 11) := box36647_11_gram410_run24Rows.map Grid.ofRows
private theorem box36647_11_gram410_run24_eq : (box36647_11_gram410_run16.bind (run row36647Orientation.signs 8 0x421042a840a882a780a782a6a083706380438672a372a0726052874263a1a361)) = box36647_11_gram410_run24 := by decide +kernel

private def box36647_11_gram410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram410_run24.bind (run row36647Orientation.signs 8 0x421042a840a882a780a782a6a0837063))).map Grid.toRows)
private def box36647_11_gram410_run32 : Option (Grid 11) := box36647_11_gram410_run32Rows.map Grid.ofRows
private theorem box36647_11_gram410_run32_eq : (box36647_11_gram410_run24.bind (run row36647Orientation.signs 8 0x421042a840a882a780a782a6a0837063)) = box36647_11_gram410_run32 := by decide +kernel

private theorem box36647_11_gram410_run : box36647_11_gram409_left.bind (run row36647Orientation.signs 40 0x421042a840a882a780a782a6a083706380438672a372a0726052874263a1a3617041403182303120421043a88043637232a1a0614051a321327043a8317621a5a175a465716561949154506260525041) = box36647_11_gram410_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x421042a840a882a780a782a6a083706380438672a372a0726052874263a1a3617041403182303120421043a88043637232a1a0614051a321327043a8317621a5a175a465716561949154506260525041 box36647_11_gram410_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x421042a840a882a780a782a6a083706380438672a372a0726052874263a1a3617041403182303120421043a88043637232a1a0614051a321327043a8317621a5 box36647_11_gram410_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x421042a840a882a780a782a6a083706380438672a372a0726052874263a1a3617041403182303120421043a880436372 box36647_11_gram410_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x421042a840a882a780a782a6a083706380438672a372a0726052874263a1a361 box36647_11_gram410_run24_eq (box36647_11_gram410_run32_eq))))

def box36647_11_gram410 : Tree 11 := .close 40 0x421042a840a882a780a782a6a083706380438672a372a0726052874263a1a3617041403182303120421043a88043637232a1a0614051a321327043a8317621a5a175a465716561949154506260525041
private theorem box36647_11_gram410_checked : box36647_11_gram410.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram409_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram410_run (by decide +kernel)

private def box36647_11_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram409_right.bind (run row36647Orientation.signs 8 0x21a02176a175716561949154a0838043a07295626152a342a06140517041327043a842962176a475619492549154a37250626052a34242514051704150413270))).map Grid.toRows)
private def box36647_11_gram411_run0 : Option (Grid 11) := box36647_11_gram411_run0Rows.map Grid.ofRows
private theorem box36647_11_gram411_run0_eq : (box36647_11_gram409_right.bind (run row36647Orientation.signs 8 0x21a02176a175716561949154a0838043a07295626152a342a06140517041327043a842962176a475619492549154a37250626052a34242514051704150413270)) = box36647_11_gram411_run0 := by decide +kernel

private def box36647_11_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram411_run0.bind (run row36647Orientation.signs 8 0x21a02176a175716561949154a0838043a07295626152a342a06140517041327043a842962176a475619492549154a372))).map Grid.toRows)
private def box36647_11_gram411_run8 : Option (Grid 11) := box36647_11_gram411_run8Rows.map Grid.ofRows
private theorem box36647_11_gram411_run8_eq : (box36647_11_gram411_run0.bind (run row36647Orientation.signs 8 0x21a02176a175716561949154a0838043a07295626152a342a06140517041327043a842962176a475619492549154a372)) = box36647_11_gram411_run8 := by decide +kernel

private def box36647_11_gram411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram411_run8.bind (run row36647Orientation.signs 8 0x21a02176a175716561949154a0838043a07295626152a342a061405170413270))).map Grid.toRows)
private def box36647_11_gram411_run16 : Option (Grid 11) := box36647_11_gram411_run16Rows.map Grid.ofRows
private theorem box36647_11_gram411_run16_eq : (box36647_11_gram411_run8.bind (run row36647Orientation.signs 8 0x21a02176a175716561949154a0838043a07295626152a342a061405170413270)) = box36647_11_gram411_run16 := by decide +kernel

private def box36647_11_gram411_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram411_run16.bind (run row36647Orientation.signs 8 0x21a02176a175716561949154a0838043))).map Grid.toRows)
private def box36647_11_gram411_run24 : Option (Grid 11) := box36647_11_gram411_run24Rows.map Grid.ofRows
private theorem box36647_11_gram411_run24_eq : (box36647_11_gram411_run16.bind (run row36647Orientation.signs 8 0x21a02176a175716561949154a0838043)) = box36647_11_gram411_run24 := by decide +kernel

private theorem box36647_11_gram411_run : box36647_11_gram409_right.bind (run row36647Orientation.signs 32 0x21a02176a175716561949154a0838043a07295626152a342a06140517041327043a842962176a475619492549154a37250626052a34242514051704150413270) = box36647_11_gram411_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x21a02176a175716561949154a0838043a07295626152a342a06140517041327043a842962176a475619492549154a37250626052a34242514051704150413270 box36647_11_gram411_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x21a02176a175716561949154a0838043a07295626152a342a06140517041327043a842962176a475619492549154a372 box36647_11_gram411_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x21a02176a175716561949154a0838043a07295626152a342a061405170413270 box36647_11_gram411_run16_eq (box36647_11_gram411_run24_eq)))

def box36647_11_gram411 : Tree 11 := .close 32 0x21a02176a175716561949154a0838043a07295626152a342a06140517041327043a842962176a475619492549154a37250626052a34242514051704150413270
private theorem box36647_11_gram411_checked : box36647_11_gram411.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram409_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram411_run (by decide +kernel)

def box36647_11_gram409 : Tree 11 := .split 44 0x43a8506261524051a321607250627041317621a5a175716563726072615240517041327021a5a1757165a0625062615242766072704174969576927676a521a5a475a175617571a2a75282a676a572a521a5a7657465a265 4 5 (12231384150709) box36647_11_gram410 box36647_11_gram411
private theorem box36647_11_gram409_checked : box36647_11_gram409.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram399_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram409_run box36647_11_gram409_left_eq box36647_11_gram409_right_eq box36647_11_gram410_checked box36647_11_gram411_checked

def box36647_11_gram399 : Tree 11 := .split 5 0x42764296749598649564 5 6 (186899799350856) box36647_11_gram400 box36647_11_gram409
private theorem box36647_11_gram399_checked : box36647_11_gram399.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram387_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram399_run box36647_11_gram399_left_eq box36647_11_gram399_right_eq box36647_11_gram400_checked box36647_11_gram409_checked

def box36647_11_gram387 : Tree 11 := .split 3 0x9154a4514051 4 6 (-174423483979418) box36647_11_gram388 box36647_11_gram399
theorem box36647_11_gram387_checked : box36647_11_gram387.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram386_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram387_run box36647_11_gram387_left_eq box36647_11_gram387_right_eq box36647_11_gram388_checked box36647_11_gram399_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
