module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_15_gram370_run : box36653_15_gram369_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram369_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram369_left

private def box36653_15_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram369_left 0 0 0 8 (53751889668118) false).map Grid.toRows)
private def box36653_15_gram370_left : Option (Grid 11) := box36653_15_gram370_leftRows.map Grid.ofRows
private theorem box36653_15_gram370_left_eq : splitChild? row36653Orientation.signs box36653_15_gram369_left 0 0 0 8 (53751889668118) false = box36653_15_gram370_left := by decide +kernel

private def box36653_15_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram369_left 0 0 0 8 (53751889668118) true).map Grid.toRows)
private def box36653_15_gram370_right : Option (Grid 11) := box36653_15_gram370_rightRows.map Grid.ofRows
private theorem box36653_15_gram370_right_eq : splitChild? row36653Orientation.signs box36653_15_gram369_left 0 0 0 8 (53751889668118) true = box36653_15_gram370_right := by decide +kernel

private def box36653_15_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram370_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_15_gram371_run0 : Option (Grid 11) := box36653_15_gram371_run0Rows.map Grid.ofRows
private theorem box36653_15_gram371_run0_eq : (box36653_15_gram370_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_15_gram371_run0 := by decide +kernel

private theorem box36653_15_gram371_run : box36653_15_gram370_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_15_gram371_run0 :=
  box36653_15_gram371_run0_eq

private def box36653_15_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram371_run0 0 0 5 8 (-53751889668118) false).map Grid.toRows)
private def box36653_15_gram371_left : Option (Grid 11) := box36653_15_gram371_leftRows.map Grid.ofRows
private theorem box36653_15_gram371_left_eq : splitChild? row36653Orientation.signs box36653_15_gram371_run0 0 0 5 8 (-53751889668118) false = box36653_15_gram371_left := by decide +kernel

private def box36653_15_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram371_run0 0 0 5 8 (-53751889668118) true).map Grid.toRows)
private def box36653_15_gram371_right : Option (Grid 11) := box36653_15_gram371_rightRows.map Grid.ofRows
private theorem box36653_15_gram371_right_eq : splitChild? row36653Orientation.signs box36653_15_gram371_run0 0 0 5 8 (-53751889668118) true = box36653_15_gram371_right := by decide +kernel

private def box36653_15_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram371_left.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_15_gram372_run0 : Option (Grid 11) := box36653_15_gram372_run0Rows.map Grid.ofRows
private theorem box36653_15_gram372_run0_eq : (box36653_15_gram371_left.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_15_gram372_run0 := by decide +kernel

private theorem box36653_15_gram372_run : box36653_15_gram371_left.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_15_gram372_run0 :=
  box36653_15_gram372_run0_eq

private def box36653_15_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram372_run0 0 0 0 5 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram372_left : Option (Grid 11) := box36653_15_gram372_leftRows.map Grid.ofRows
private theorem box36653_15_gram372_left_eq : splitChild? row36653Orientation.signs box36653_15_gram372_run0 0 0 0 5 (127423732327198) false = box36653_15_gram372_left := by decide +kernel

private def box36653_15_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram372_run0 0 0 0 5 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram372_right : Option (Grid 11) := box36653_15_gram372_rightRows.map Grid.ofRows
private theorem box36653_15_gram372_right_eq : splitChild? row36653Orientation.signs box36653_15_gram372_run0 0 0 0 5 (127423732327198) true = box36653_15_gram372_right := by decide +kernel

private def box36653_15_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram372_left.bind (run row36653Orientation.signs 8 0xa685652060856520608565206085652060856520531053a860856032a38065203120a08560856582a0523180825081502150))).map Grid.toRows)
private def box36653_15_gram373_run0 : Option (Grid 11) := box36653_15_gram373_run0Rows.map Grid.ofRows
private theorem box36653_15_gram373_run0_eq : (box36653_15_gram372_left.bind (run row36653Orientation.signs 8 0xa685652060856520608565206085652060856520531053a860856032a38065203120a08560856582a0523180825081502150)) = box36653_15_gram373_run0 := by decide +kernel

private def box36653_15_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram373_run0.bind (run row36653Orientation.signs 8 0xa685652060856520608565206085652060856520531053a860856032a38065203120))).map Grid.toRows)
private def box36653_15_gram373_run8 : Option (Grid 11) := box36653_15_gram373_run8Rows.map Grid.ofRows
private theorem box36653_15_gram373_run8_eq : (box36653_15_gram373_run0.bind (run row36653Orientation.signs 8 0xa685652060856520608565206085652060856520531053a860856032a38065203120)) = box36653_15_gram373_run8 := by decide +kernel

private def box36653_15_gram373_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram373_run8.bind (run row36653Orientation.signs 8 0xa68565206085652060856520608565206085))).map Grid.toRows)
private def box36653_15_gram373_run16 : Option (Grid 11) := box36653_15_gram373_run16Rows.map Grid.ofRows
private theorem box36653_15_gram373_run16_eq : (box36653_15_gram373_run8.bind (run row36653Orientation.signs 8 0xa68565206085652060856520608565206085)) = box36653_15_gram373_run16 := by decide +kernel

private def box36653_15_gram373_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram373_run16.bind (run row36653Orientation.signs 1 0xa685))).map Grid.toRows)
private def box36653_15_gram373_run24 : Option (Grid 11) := box36653_15_gram373_run24Rows.map Grid.ofRows
private theorem box36653_15_gram373_run24_eq : (box36653_15_gram373_run16.bind (run row36653Orientation.signs 1 0xa685)) = box36653_15_gram373_run24 := by decide +kernel

private theorem box36653_15_gram373_run : box36653_15_gram372_left.bind (run row36653Orientation.signs 25 0xa685652060856520608565206085652060856520531053a860856032a38065203120a08560856582a0523180825081502150) = box36653_15_gram373_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0xa685652060856520608565206085652060856520531053a860856032a38065203120a08560856582a0523180825081502150 box36653_15_gram373_run0_eq (run_from_eq row36653Orientation.signs 8 9 0xa685652060856520608565206085652060856520531053a860856032a38065203120 box36653_15_gram373_run8_eq (run_from_eq row36653Orientation.signs 8 1 0xa68565206085652060856520608565206085 box36653_15_gram373_run16_eq (box36653_15_gram373_run24_eq)))

private def box36653_15_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram373_run24 0 0 0 8 (29194608781758) false).map Grid.toRows)
private def box36653_15_gram373_left : Option (Grid 11) := box36653_15_gram373_leftRows.map Grid.ofRows
private theorem box36653_15_gram373_left_eq : splitChild? row36653Orientation.signs box36653_15_gram373_run24 0 0 0 8 (29194608781758) false = box36653_15_gram373_left := by decide +kernel

private def box36653_15_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram373_run24 0 0 0 8 (29194608781758) true).map Grid.toRows)
private def box36653_15_gram373_right : Option (Grid 11) := box36653_15_gram373_rightRows.map Grid.ofRows
private theorem box36653_15_gram373_right_eq : splitChild? row36653Orientation.signs box36653_15_gram373_run24 0 0 0 8 (29194608781758) true = box36653_15_gram373_right := by decide +kernel

private def box36653_15_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram373_left.bind (run row36653Orientation.signs 8 0x6510618460848164653240516480548081406120321053a64086316561a46084653260324051a6806480548064503210a165a0656184653260324051a6805480645031506120321053a8a0856085a365a08354a1408165805380a18031808150))).map Grid.toRows)
private def box36653_15_gram374_run0 : Option (Grid 11) := box36653_15_gram374_run0Rows.map Grid.ofRows
private theorem box36653_15_gram374_run0_eq : (box36653_15_gram373_left.bind (run row36653Orientation.signs 8 0x6510618460848164653240516480548081406120321053a64086316561a46084653260324051a6806480548064503210a165a0656184653260324051a6805480645031506120321053a8a0856085a365a08354a1408165805380a18031808150)) = box36653_15_gram374_run0 := by decide +kernel

private def box36653_15_gram374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram374_run0.bind (run row36653Orientation.signs 8 0x6510618460848164653240516480548081406120321053a64086316561a46084653260324051a6806480548064503210a165a0656184653260324051a6805480645031506120321053a8a0856085a365))).map Grid.toRows)
private def box36653_15_gram374_run8 : Option (Grid 11) := box36653_15_gram374_run8Rows.map Grid.ofRows
private theorem box36653_15_gram374_run8_eq : (box36653_15_gram374_run0.bind (run row36653Orientation.signs 8 0x6510618460848164653240516480548081406120321053a64086316561a46084653260324051a6806480548064503210a165a0656184653260324051a6805480645031506120321053a8a0856085a365)) = box36653_15_gram374_run8 := by decide +kernel

private def box36653_15_gram374_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram374_run8.bind (run row36653Orientation.signs 8 0x6510618460848164653240516480548081406120321053a64086316561a46084653260324051a6806480548064503210a165a0656184653260324051a6805480))).map Grid.toRows)
private def box36653_15_gram374_run16 : Option (Grid 11) := box36653_15_gram374_run16Rows.map Grid.ofRows
private theorem box36653_15_gram374_run16_eq : (box36653_15_gram374_run8.bind (run row36653Orientation.signs 8 0x6510618460848164653240516480548081406120321053a64086316561a46084653260324051a6806480548064503210a165a0656184653260324051a6805480)) = box36653_15_gram374_run16 := by decide +kernel

private def box36653_15_gram374_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram374_run16.bind (run row36653Orientation.signs 8 0x6510618460848164653240516480548081406120321053a64086316561a46084653260324051a6806480548064503210))).map Grid.toRows)
private def box36653_15_gram374_run24 : Option (Grid 11) := box36653_15_gram374_run24Rows.map Grid.ofRows
private theorem box36653_15_gram374_run24_eq : (box36653_15_gram374_run16.bind (run row36653Orientation.signs 8 0x6510618460848164653240516480548081406120321053a64086316561a46084653260324051a6806480548064503210)) = box36653_15_gram374_run24 := by decide +kernel

private def box36653_15_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram374_run24.bind (run row36653Orientation.signs 8 0x6510618460848164653240516480548081406120321053a64086316561a46084))).map Grid.toRows)
private def box36653_15_gram374_run32 : Option (Grid 11) := box36653_15_gram374_run32Rows.map Grid.ofRows
private theorem box36653_15_gram374_run32_eq : (box36653_15_gram374_run24.bind (run row36653Orientation.signs 8 0x6510618460848164653240516480548081406120321053a64086316561a46084)) = box36653_15_gram374_run32 := by decide +kernel

private def box36653_15_gram374_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram374_run32.bind (run row36653Orientation.signs 8 0x65106184608481646532405164805480))).map Grid.toRows)
private def box36653_15_gram374_run40 : Option (Grid 11) := box36653_15_gram374_run40Rows.map Grid.ofRows
private theorem box36653_15_gram374_run40_eq : (box36653_15_gram374_run32.bind (run row36653Orientation.signs 8 0x65106184608481646532405164805480)) = box36653_15_gram374_run40 := by decide +kernel

private theorem box36653_15_gram374_run : box36653_15_gram373_left.bind (run row36653Orientation.signs 48 0x6510618460848164653240516480548081406120321053a64086316561a46084653260324051a6806480548064503210a165a0656184653260324051a6805480645031506120321053a8a0856085a365a08354a1408165805380a18031808150) = box36653_15_gram374_run40 :=
  run_from_eq row36653Orientation.signs 8 40 0x6510618460848164653240516480548081406120321053a64086316561a46084653260324051a6806480548064503210a165a0656184653260324051a6805480645031506120321053a8a0856085a365a08354a1408165805380a18031808150 box36653_15_gram374_run0_eq (run_from_eq row36653Orientation.signs 8 32 0x6510618460848164653240516480548081406120321053a64086316561a46084653260324051a6806480548064503210a165a0656184653260324051a6805480645031506120321053a8a0856085a365 box36653_15_gram374_run8_eq (run_from_eq row36653Orientation.signs 8 24 0x6510618460848164653240516480548081406120321053a64086316561a46084653260324051a6806480548064503210a165a0656184653260324051a6805480 box36653_15_gram374_run16_eq (run_from_eq row36653Orientation.signs 8 16 0x6510618460848164653240516480548081406120321053a64086316561a46084653260324051a6806480548064503210 box36653_15_gram374_run24_eq (run_from_eq row36653Orientation.signs 8 8 0x6510618460848164653240516480548081406120321053a64086316561a46084 box36653_15_gram374_run32_eq (box36653_15_gram374_run40_eq)))))

def box36653_15_gram374 : Tree 11 := .close 48 0x6510618460848164653240516480548081406120321053a64086316561a46084653260324051a6806480548064503210a165a0656184653260324051a6805480645031506120321053a8a0856085a365a08354a1408165805380a18031808150
private theorem box36653_15_gram374_checked : box36653_15_gram374.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram373_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram374_run (by decide +kernel)

private def box36653_15_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram373_right.bind (run row36653Orientation.signs 8 0x8540541050a8408680a56085a083405185a064a054a0a68080a5a365a083a3526532603240515480321053a8a285a085a3654081a3805380318082508150))).map Grid.toRows)
private def box36653_15_gram375_run0 : Option (Grid 11) := box36653_15_gram375_run0Rows.map Grid.ofRows
private theorem box36653_15_gram375_run0_eq : (box36653_15_gram373_right.bind (run row36653Orientation.signs 8 0x8540541050a8408680a56085a083405185a064a054a0a68080a5a365a083a3526532603240515480321053a8a285a085a3654081a3805380318082508150)) = box36653_15_gram375_run0 := by decide +kernel

private def box36653_15_gram375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram375_run0.bind (run row36653Orientation.signs 8 0x8540541050a8408680a56085a083405185a064a054a0a68080a5a365a083a3526532603240515480321053a8a285))).map Grid.toRows)
private def box36653_15_gram375_run8 : Option (Grid 11) := box36653_15_gram375_run8Rows.map Grid.ofRows
private theorem box36653_15_gram375_run8_eq : (box36653_15_gram375_run0.bind (run row36653Orientation.signs 8 0x8540541050a8408680a56085a083405185a064a054a0a68080a5a365a083a3526532603240515480321053a8a285)) = box36653_15_gram375_run8 := by decide +kernel

private def box36653_15_gram375_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram375_run8.bind (run row36653Orientation.signs 8 0x8540541050a8408680a56085a083405185a064a054a0a68080a5a365a083))).map Grid.toRows)
private def box36653_15_gram375_run16 : Option (Grid 11) := box36653_15_gram375_run16Rows.map Grid.ofRows
private theorem box36653_15_gram375_run16_eq : (box36653_15_gram375_run8.bind (run row36653Orientation.signs 8 0x8540541050a8408680a56085a083405185a064a054a0a68080a5a365a083)) = box36653_15_gram375_run16 := by decide +kernel

private def box36653_15_gram375_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram375_run16.bind (run row36653Orientation.signs 7 0x8540541050a8408680a56085a083))).map Grid.toRows)
private def box36653_15_gram375_run24 : Option (Grid 11) := box36653_15_gram375_run24Rows.map Grid.ofRows
private theorem box36653_15_gram375_run24_eq : (box36653_15_gram375_run16.bind (run row36653Orientation.signs 7 0x8540541050a8408680a56085a083)) = box36653_15_gram375_run24 := by decide +kernel

private theorem box36653_15_gram375_run : box36653_15_gram373_right.bind (run row36653Orientation.signs 31 0x8540541050a8408680a56085a083405185a064a054a0a68080a5a365a083a3526532603240515480321053a8a285a085a3654081a3805380318082508150) = box36653_15_gram375_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x8540541050a8408680a56085a083405185a064a054a0a68080a5a365a083a3526532603240515480321053a8a285a085a3654081a3805380318082508150 box36653_15_gram375_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x8540541050a8408680a56085a083405185a064a054a0a68080a5a365a083a3526532603240515480321053a8a285 box36653_15_gram375_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x8540541050a8408680a56085a083405185a064a054a0a68080a5a365a083 box36653_15_gram375_run16_eq (box36653_15_gram375_run24_eq)))

def box36653_15_gram375 : Tree 11 := .close 31 0x8540541050a8408680a56085a083405185a064a054a0a68080a5a365a083a3526532603240515480321053a8a285a085a3654081a3805380318082508150
private theorem box36653_15_gram375_checked : box36653_15_gram375.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram373_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram375_run (by decide +kernel)

def box36653_15_gram373 : Tree 11 := .split 25 0xa685652060856520608565206085652060856520531053a860856032a38065203120a08560856582a0523180825081502150 0 8 (29194608781758) box36653_15_gram374 box36653_15_gram375
private theorem box36653_15_gram373_checked : box36653_15_gram373.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram372_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram373_run box36653_15_gram373_left_eq box36653_15_gram373_right_eq box36653_15_gram374_checked box36653_15_gram375_checked

private def box36653_15_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram372_right.bind (run row36653Orientation.signs 7 0xa0525310a2853180825081502150))).map Grid.toRows)
private def box36653_15_gram376_run0 : Option (Grid 11) := box36653_15_gram376_run0Rows.map Grid.ofRows
private theorem box36653_15_gram376_run0_eq : (box36653_15_gram372_right.bind (run row36653Orientation.signs 7 0xa0525310a2853180825081502150)) = box36653_15_gram376_run0 := by decide +kernel

private theorem box36653_15_gram376_run : box36653_15_gram372_right.bind (run row36653Orientation.signs 7 0xa0525310a2853180825081502150) = box36653_15_gram376_run0 :=
  box36653_15_gram376_run0_eq

private def box36653_15_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram376_run0 0 0 0 8 (29194608781758) false).map Grid.toRows)
private def box36653_15_gram376_left : Option (Grid 11) := box36653_15_gram376_leftRows.map Grid.ofRows
private theorem box36653_15_gram376_left_eq : splitChild? row36653Orientation.signs box36653_15_gram376_run0 0 0 0 8 (29194608781758) false = box36653_15_gram376_left := by decide +kernel

private def box36653_15_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram376_run0 0 0 0 8 (29194608781758) true).map Grid.toRows)
private def box36653_15_gram376_right : Option (Grid 11) := box36653_15_gram376_rightRows.map Grid.ofRows
private theorem box36653_15_gram376_right_eq : splitChild? row36653Orientation.signs box36653_15_gram376_run0 0 0 0 8 (29194608781758) true = box36653_15_gram376_right := by decide +kernel

private def box36653_15_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram376_left.bind (run row36653Orientation.signs 8 0x542054104286408660844051648054806450608440515480645065324051548053103210408131808150))).map Grid.toRows)
private def box36653_15_gram377_run0 : Option (Grid 11) := box36653_15_gram377_run0Rows.map Grid.ofRows
private theorem box36653_15_gram377_run0_eq : (box36653_15_gram376_left.bind (run row36653Orientation.signs 8 0x542054104286408660844051648054806450608440515480645065324051548053103210408131808150)) = box36653_15_gram377_run0 := by decide +kernel

private def box36653_15_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram377_run0.bind (run row36653Orientation.signs 8 0x5420541042864086608440516480548064506084405154806450))).map Grid.toRows)
private def box36653_15_gram377_run8 : Option (Grid 11) := box36653_15_gram377_run8Rows.map Grid.ofRows
private theorem box36653_15_gram377_run8_eq : (box36653_15_gram377_run0.bind (run row36653Orientation.signs 8 0x5420541042864086608440516480548064506084405154806450)) = box36653_15_gram377_run8 := by decide +kernel

private def box36653_15_gram377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram377_run8.bind (run row36653Orientation.signs 5 0x54205410428640866084))).map Grid.toRows)
private def box36653_15_gram377_run16 : Option (Grid 11) := box36653_15_gram377_run16Rows.map Grid.ofRows
private theorem box36653_15_gram377_run16_eq : (box36653_15_gram377_run8.bind (run row36653Orientation.signs 5 0x54205410428640866084)) = box36653_15_gram377_run16 := by decide +kernel

private theorem box36653_15_gram377_run : box36653_15_gram376_left.bind (run row36653Orientation.signs 21 0x542054104286408660844051648054806450608440515480645065324051548053103210408131808150) = box36653_15_gram377_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x542054104286408660844051648054806450608440515480645065324051548053103210408131808150 box36653_15_gram377_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x5420541042864086608440516480548064506084405154806450 box36653_15_gram377_run8_eq (box36653_15_gram377_run16_eq))

def box36653_15_gram377 : Tree 11 := .close 21 0x542054104286408660844051648054806450608440515480645065324051548053103210408131808150
private theorem box36653_15_gram377_checked : box36653_15_gram377.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram376_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram377_run (by decide +kernel)

private def box36653_15_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram376_right.bind (run row36653Orientation.signs 8 0xa083a380a0836032a3803210a085a083408131808150))).map Grid.toRows)
private def box36653_15_gram378_run0 : Option (Grid 11) := box36653_15_gram378_run0Rows.map Grid.ofRows
private theorem box36653_15_gram378_run0_eq : (box36653_15_gram376_right.bind (run row36653Orientation.signs 8 0xa083a380a0836032a3803210a085a083408131808150)) = box36653_15_gram378_run0 := by decide +kernel

private def box36653_15_gram378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram378_run0.bind (run row36653Orientation.signs 3 0xa083a380a083))).map Grid.toRows)
private def box36653_15_gram378_run8 : Option (Grid 11) := box36653_15_gram378_run8Rows.map Grid.ofRows
private theorem box36653_15_gram378_run8_eq : (box36653_15_gram378_run0.bind (run row36653Orientation.signs 3 0xa083a380a083)) = box36653_15_gram378_run8 := by decide +kernel

private theorem box36653_15_gram378_run : box36653_15_gram376_right.bind (run row36653Orientation.signs 11 0xa083a380a0836032a3803210a085a083408131808150) = box36653_15_gram378_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa083a380a0836032a3803210a085a083408131808150 box36653_15_gram378_run0_eq (box36653_15_gram378_run8_eq)

private def box36653_15_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram378_run8 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram378_left : Option (Grid 11) := box36653_15_gram378_leftRows.map Grid.ofRows
private theorem box36653_15_gram378_left_eq : splitChild? row36653Orientation.signs box36653_15_gram378_run8 0 0 5 8 (-78309170554478) false = box36653_15_gram378_left := by decide +kernel

private def box36653_15_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram378_run8 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram378_right : Option (Grid 11) := box36653_15_gram378_rightRows.map Grid.ofRows
private theorem box36653_15_gram378_right_eq : splitChild? row36653Orientation.signs box36653_15_gram378_run8 0 0 5 8 (-78309170554478) true = box36653_15_gram378_right := by decide +kernel

private def box36653_15_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram378_left.bind (run row36653Orientation.signs 8 0x5420541050a840a6428680a5a685a083603264a1405185a050a854a680a5a685a1656184a083645365326132a18032503150612053a8a365a680a685a0856085653253808150))).map Grid.toRows)
private def box36653_15_gram379_run0 : Option (Grid 11) := box36653_15_gram379_run0Rows.map Grid.ofRows
private theorem box36653_15_gram379_run0_eq : (box36653_15_gram378_left.bind (run row36653Orientation.signs 8 0x5420541050a840a6428680a5a685a083603264a1405185a050a854a680a5a685a1656184a083645365326132a18032503150612053a8a365a680a685a0856085653253808150)) = box36653_15_gram379_run0 := by decide +kernel

private def box36653_15_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram379_run0.bind (run row36653Orientation.signs 8 0x5420541050a840a6428680a5a685a083603264a1405185a050a854a680a5a685a1656184a083645365326132a18032503150612053a8))).map Grid.toRows)
private def box36653_15_gram379_run8 : Option (Grid 11) := box36653_15_gram379_run8Rows.map Grid.ofRows
private theorem box36653_15_gram379_run8_eq : (box36653_15_gram379_run0.bind (run row36653Orientation.signs 8 0x5420541050a840a6428680a5a685a083603264a1405185a050a854a680a5a685a1656184a083645365326132a18032503150612053a8)) = box36653_15_gram379_run8 := by decide +kernel

private def box36653_15_gram379_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram379_run8.bind (run row36653Orientation.signs 8 0x5420541050a840a6428680a5a685a083603264a1405185a050a854a680a5a685a1656184a083))).map Grid.toRows)
private def box36653_15_gram379_run16 : Option (Grid 11) := box36653_15_gram379_run16Rows.map Grid.ofRows
private theorem box36653_15_gram379_run16_eq : (box36653_15_gram379_run8.bind (run row36653Orientation.signs 8 0x5420541050a840a6428680a5a685a083603264a1405185a050a854a680a5a685a1656184a083)) = box36653_15_gram379_run16 := by decide +kernel

private def box36653_15_gram379_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram379_run16.bind (run row36653Orientation.signs 8 0x5420541050a840a6428680a5a685a083603264a14051))).map Grid.toRows)
private def box36653_15_gram379_run24 : Option (Grid 11) := box36653_15_gram379_run24Rows.map Grid.ofRows
private theorem box36653_15_gram379_run24_eq : (box36653_15_gram379_run16.bind (run row36653Orientation.signs 8 0x5420541050a840a6428680a5a685a083603264a14051)) = box36653_15_gram379_run24 := by decide +kernel

private def box36653_15_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram379_run24.bind (run row36653Orientation.signs 3 0x5420541050a8))).map Grid.toRows)
private def box36653_15_gram379_run32 : Option (Grid 11) := box36653_15_gram379_run32Rows.map Grid.ofRows
private theorem box36653_15_gram379_run32_eq : (box36653_15_gram379_run24.bind (run row36653Orientation.signs 3 0x5420541050a8)) = box36653_15_gram379_run32 := by decide +kernel

private theorem box36653_15_gram379_run : box36653_15_gram378_left.bind (run row36653Orientation.signs 35 0x5420541050a840a6428680a5a685a083603264a1405185a050a854a680a5a685a1656184a083645365326132a18032503150612053a8a365a680a685a0856085653253808150) = box36653_15_gram379_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x5420541050a840a6428680a5a685a083603264a1405185a050a854a680a5a685a1656184a083645365326132a18032503150612053a8a365a680a685a0856085653253808150 box36653_15_gram379_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x5420541050a840a6428680a5a685a083603264a1405185a050a854a680a5a685a1656184a083645365326132a18032503150612053a8 box36653_15_gram379_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x5420541050a840a6428680a5a685a083603264a1405185a050a854a680a5a685a1656184a083 box36653_15_gram379_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x5420541050a840a6428680a5a685a083603264a14051 box36653_15_gram379_run24_eq (box36653_15_gram379_run32_eq))))

def box36653_15_gram379 : Tree 11 := .close 35 0x5420541050a840a6428680a5a685a083603264a1405185a050a854a680a5a685a1656184a083645365326132a18032503150612053a8a365a680a685a0856085653253808150
private theorem box36653_15_gram379_checked : box36653_15_gram379.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram378_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram379_run (by decide +kernel)

private def box36653_15_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram378_right.bind (run row36653Orientation.signs 8 0x65406520541040a6a6856084a083405164805480a640652064204286a36560a4a083a3524251405164a0a68054803210a685a285a08560856532405154805380318082508150))).map Grid.toRows)
private def box36653_15_gram380_run0 : Option (Grid 11) := box36653_15_gram380_run0Rows.map Grid.ofRows
private theorem box36653_15_gram380_run0_eq : (box36653_15_gram378_right.bind (run row36653Orientation.signs 8 0x65406520541040a6a6856084a083405164805480a640652064204286a36560a4a083a3524251405164a0a68054803210a685a285a08560856532405154805380318082508150)) = box36653_15_gram380_run0 := by decide +kernel

private def box36653_15_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram380_run0.bind (run row36653Orientation.signs 8 0x65406520541040a6a6856084a083405164805480a640652064204286a36560a4a083a3524251405164a0a68054803210a685a285a085))).map Grid.toRows)
private def box36653_15_gram380_run8 : Option (Grid 11) := box36653_15_gram380_run8Rows.map Grid.ofRows
private theorem box36653_15_gram380_run8_eq : (box36653_15_gram380_run0.bind (run row36653Orientation.signs 8 0x65406520541040a6a6856084a083405164805480a640652064204286a36560a4a083a3524251405164a0a68054803210a685a285a085)) = box36653_15_gram380_run8 := by decide +kernel

private def box36653_15_gram380_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram380_run8.bind (run row36653Orientation.signs 8 0x65406520541040a6a6856084a083405164805480a640652064204286a36560a4a083a3524251))).map Grid.toRows)
private def box36653_15_gram380_run16 : Option (Grid 11) := box36653_15_gram380_run16Rows.map Grid.ofRows
private theorem box36653_15_gram380_run16_eq : (box36653_15_gram380_run8.bind (run row36653Orientation.signs 8 0x65406520541040a6a6856084a083405164805480a640652064204286a36560a4a083a3524251)) = box36653_15_gram380_run16 := by decide +kernel

private def box36653_15_gram380_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram380_run16.bind (run row36653Orientation.signs 8 0x65406520541040a6a6856084a083405164805480a640))).map Grid.toRows)
private def box36653_15_gram380_run24 : Option (Grid 11) := box36653_15_gram380_run24Rows.map Grid.ofRows
private theorem box36653_15_gram380_run24_eq : (box36653_15_gram380_run16.bind (run row36653Orientation.signs 8 0x65406520541040a6a6856084a083405164805480a640)) = box36653_15_gram380_run24 := by decide +kernel

private def box36653_15_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram380_run24.bind (run row36653Orientation.signs 3 0x654065205410))).map Grid.toRows)
private def box36653_15_gram380_run32 : Option (Grid 11) := box36653_15_gram380_run32Rows.map Grid.ofRows
private theorem box36653_15_gram380_run32_eq : (box36653_15_gram380_run24.bind (run row36653Orientation.signs 3 0x654065205410)) = box36653_15_gram380_run32 := by decide +kernel

private theorem box36653_15_gram380_run : box36653_15_gram378_right.bind (run row36653Orientation.signs 35 0x65406520541040a6a6856084a083405164805480a640652064204286a36560a4a083a3524251405164a0a68054803210a685a285a08560856532405154805380318082508150) = box36653_15_gram380_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x65406520541040a6a6856084a083405164805480a640652064204286a36560a4a083a3524251405164a0a68054803210a685a285a08560856532405154805380318082508150 box36653_15_gram380_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x65406520541040a6a6856084a083405164805480a640652064204286a36560a4a083a3524251405164a0a68054803210a685a285a085 box36653_15_gram380_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x65406520541040a6a6856084a083405164805480a640652064204286a36560a4a083a3524251 box36653_15_gram380_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x65406520541040a6a6856084a083405164805480a640 box36653_15_gram380_run24_eq (box36653_15_gram380_run32_eq))))

def box36653_15_gram380 : Tree 11 := .close 35 0x65406520541040a6a6856084a083405164805480a640652064204286a36560a4a083a3524251405164a0a68054803210a685a285a08560856532405154805380318082508150
private theorem box36653_15_gram380_checked : box36653_15_gram380.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram378_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram380_run (by decide +kernel)

def box36653_15_gram378 : Tree 11 := .split 11 0xa083a380a0836032a3803210a085a083408131808150 5 8 (-78309170554478) box36653_15_gram379 box36653_15_gram380
private theorem box36653_15_gram378_checked : box36653_15_gram378.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram376_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram378_run box36653_15_gram378_left_eq box36653_15_gram378_right_eq box36653_15_gram379_checked box36653_15_gram380_checked

def box36653_15_gram376 : Tree 11 := .split 7 0xa0525310a2853180825081502150 0 8 (29194608781758) box36653_15_gram377 box36653_15_gram378
private theorem box36653_15_gram376_checked : box36653_15_gram376.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram372_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram376_run box36653_15_gram376_left_eq box36653_15_gram376_right_eq box36653_15_gram377_checked box36653_15_gram378_checked

def box36653_15_gram372 : Tree 11 := .split 2 0xa2858250 0 5 (127423732327198) box36653_15_gram373 box36653_15_gram376
private theorem box36653_15_gram372_checked : box36653_15_gram372.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram371_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram372_run box36653_15_gram372_left_eq box36653_15_gram372_right_eq box36653_15_gram373_checked box36653_15_gram376_checked

private def box36653_15_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram371_right.bind (run row36653Orientation.signs 8 0x603254a140515480a15440515480405154804051548060856582408182508150))).map Grid.toRows)
private def box36653_15_gram381_run0 : Option (Grid 11) := box36653_15_gram381_run0Rows.map Grid.ofRows
private theorem box36653_15_gram381_run0_eq : (box36653_15_gram371_right.bind (run row36653Orientation.signs 8 0x603254a140515480a15440515480405154804051548060856582408182508150)) = box36653_15_gram381_run0 := by decide +kernel

private def box36653_15_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram381_run0.bind (run row36653Orientation.signs 8 0x603254a140515480a154405154804051))).map Grid.toRows)
private def box36653_15_gram381_run8 : Option (Grid 11) := box36653_15_gram381_run8Rows.map Grid.ofRows
private theorem box36653_15_gram381_run8_eq : (box36653_15_gram381_run0.bind (run row36653Orientation.signs 8 0x603254a140515480a154405154804051)) = box36653_15_gram381_run8 := by decide +kernel

private theorem box36653_15_gram381_run : box36653_15_gram371_right.bind (run row36653Orientation.signs 16 0x603254a140515480a15440515480405154804051548060856582408182508150) = box36653_15_gram381_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x603254a140515480a15440515480405154804051548060856582408182508150 box36653_15_gram381_run0_eq (box36653_15_gram381_run8_eq)

private def box36653_15_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram381_run8 0 0 0 5 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram381_left : Option (Grid 11) := box36653_15_gram381_leftRows.map Grid.ofRows
private theorem box36653_15_gram381_left_eq : splitChild? row36653Orientation.signs box36653_15_gram381_run8 0 0 0 5 (127423732327198) false = box36653_15_gram381_left := by decide +kernel

private def box36653_15_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram381_run8 0 0 0 5 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram381_right : Option (Grid 11) := box36653_15_gram381_rightRows.map Grid.ofRows
private theorem box36653_15_gram381_right_eq : splitChild? row36653Orientation.signs box36653_15_gram381_run8 0 0 0 5 (127423732327198) true = box36653_15_gram381_right := by decide +kernel

private def box36653_15_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram381_left.bind (run row36653Orientation.signs 8 0x846064204286408682656084806465326032405164805480642053203210608565824251405154805380318064508250815021508540))).map Grid.toRows)
private def box36653_15_gram382_run0 : Option (Grid 11) := box36653_15_gram382_run0Rows.map Grid.ofRows
private theorem box36653_15_gram382_run0_eq : (box36653_15_gram381_left.bind (run row36653Orientation.signs 8 0x846064204286408682656084806465326032405164805480642053203210608565824251405154805380318064508250815021508540)) = box36653_15_gram382_run0 := by decide +kernel

private def box36653_15_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram382_run0.bind (run row36653Orientation.signs 8 0x8460642042864086826560848064653260324051648054806420532032106085658242514051))).map Grid.toRows)
private def box36653_15_gram382_run8 : Option (Grid 11) := box36653_15_gram382_run8Rows.map Grid.ofRows
private theorem box36653_15_gram382_run8_eq : (box36653_15_gram382_run0.bind (run row36653Orientation.signs 8 0x8460642042864086826560848064653260324051648054806420532032106085658242514051)) = box36653_15_gram382_run8 := by decide +kernel

private def box36653_15_gram382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram382_run8.bind (run row36653Orientation.signs 8 0x84606420428640868265608480646532603240516480))).map Grid.toRows)
private def box36653_15_gram382_run16 : Option (Grid 11) := box36653_15_gram382_run16Rows.map Grid.ofRows
private theorem box36653_15_gram382_run16_eq : (box36653_15_gram382_run8.bind (run row36653Orientation.signs 8 0x84606420428640868265608480646532603240516480)) = box36653_15_gram382_run16 := by decide +kernel

private def box36653_15_gram382_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram382_run16.bind (run row36653Orientation.signs 3 0x846064204286))).map Grid.toRows)
private def box36653_15_gram382_run24 : Option (Grid 11) := box36653_15_gram382_run24Rows.map Grid.ofRows
private theorem box36653_15_gram382_run24_eq : (box36653_15_gram382_run16.bind (run row36653Orientation.signs 3 0x846064204286)) = box36653_15_gram382_run24 := by decide +kernel

private theorem box36653_15_gram382_run : box36653_15_gram381_left.bind (run row36653Orientation.signs 27 0x846064204286408682656084806465326032405164805480642053203210608565824251405154805380318064508250815021508540) = box36653_15_gram382_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x846064204286408682656084806465326032405164805480642053203210608565824251405154805380318064508250815021508540 box36653_15_gram382_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x8460642042864086826560848064653260324051648054806420532032106085658242514051 box36653_15_gram382_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x84606420428640868265608480646532603240516480 box36653_15_gram382_run16_eq (box36653_15_gram382_run24_eq)))

def box36653_15_gram382 : Tree 11 := .close 27 0x846064204286408682656084806465326032405164805480642053203210608565824251405154805380318064508250815021508540
private theorem box36653_15_gram382_checked : box36653_15_gram382.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram381_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram382_run (by decide +kernel)

private def box36653_15_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram381_right.bind (run row36653Orientation.signs 8 0x604242514051546042606540652064204286608460324051548064504250652032106084425140515480318064508250815021506520))).map Grid.toRows)
private def box36653_15_gram383_run0 : Option (Grid 11) := box36653_15_gram383_run0Rows.map Grid.ofRows
private theorem box36653_15_gram383_run0_eq : (box36653_15_gram381_right.bind (run row36653Orientation.signs 8 0x604242514051546042606540652064204286608460324051548064504250652032106084425140515480318064508250815021506520)) = box36653_15_gram383_run0 := by decide +kernel

private def box36653_15_gram383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram383_run0.bind (run row36653Orientation.signs 8 0x6042425140515460426065406520642042866084603240515480645042506520321060844251))).map Grid.toRows)
private def box36653_15_gram383_run8 : Option (Grid 11) := box36653_15_gram383_run8Rows.map Grid.ofRows
private theorem box36653_15_gram383_run8_eq : (box36653_15_gram383_run0.bind (run row36653Orientation.signs 8 0x6042425140515460426065406520642042866084603240515480645042506520321060844251)) = box36653_15_gram383_run8 := by decide +kernel

private def box36653_15_gram383_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram383_run8.bind (run row36653Orientation.signs 8 0x60424251405154604260654065206420428660846032))).map Grid.toRows)
private def box36653_15_gram383_run16 : Option (Grid 11) := box36653_15_gram383_run16Rows.map Grid.ofRows
private theorem box36653_15_gram383_run16_eq : (box36653_15_gram383_run8.bind (run row36653Orientation.signs 8 0x60424251405154604260654065206420428660846032)) = box36653_15_gram383_run16 := by decide +kernel

private def box36653_15_gram383_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram383_run16.bind (run row36653Orientation.signs 3 0x604242514051))).map Grid.toRows)
private def box36653_15_gram383_run24 : Option (Grid 11) := box36653_15_gram383_run24Rows.map Grid.ofRows
private theorem box36653_15_gram383_run24_eq : (box36653_15_gram383_run16.bind (run row36653Orientation.signs 3 0x604242514051)) = box36653_15_gram383_run24 := by decide +kernel

private theorem box36653_15_gram383_run : box36653_15_gram381_right.bind (run row36653Orientation.signs 27 0x604242514051546042606540652064204286608460324051548064504250652032106084425140515480318064508250815021506520) = box36653_15_gram383_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x604242514051546042606540652064204286608460324051548064504250652032106084425140515480318064508250815021506520 box36653_15_gram383_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x6042425140515460426065406520642042866084603240515480645042506520321060844251 box36653_15_gram383_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x60424251405154604260654065206420428660846032 box36653_15_gram383_run16_eq (box36653_15_gram383_run24_eq)))

def box36653_15_gram383 : Tree 11 := .close 27 0x604242514051546042606540652064204286608460324051548064504250652032106084425140515480318064508250815021506520
private theorem box36653_15_gram383_checked : box36653_15_gram383.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram381_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram383_run (by decide +kernel)

def box36653_15_gram381 : Tree 11 := .split 16 0x603254a140515480a15440515480405154804051548060856582408182508150 0 5 (127423732327198) box36653_15_gram382 box36653_15_gram383
private theorem box36653_15_gram381_checked : box36653_15_gram381.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram371_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram381_run box36653_15_gram381_left_eq box36653_15_gram381_right_eq box36653_15_gram382_checked box36653_15_gram383_checked

def box36653_15_gram371 : Tree 11 := .split 1 0xa083 5 8 (-53751889668118) box36653_15_gram372 box36653_15_gram381
private theorem box36653_15_gram371_checked : box36653_15_gram371.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram370_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram371_run box36653_15_gram371_left_eq box36653_15_gram371_right_eq box36653_15_gram372_checked box36653_15_gram381_checked

private theorem box36653_15_gram384_run : box36653_15_gram370_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram370_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram370_right

private def box36653_15_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram370_right 0 0 5 8 (-53751889668118) false).map Grid.toRows)
private def box36653_15_gram384_left : Option (Grid 11) := box36653_15_gram384_leftRows.map Grid.ofRows
private theorem box36653_15_gram384_left_eq : splitChild? row36653Orientation.signs box36653_15_gram370_right 0 0 5 8 (-53751889668118) false = box36653_15_gram384_left := by decide +kernel

private def box36653_15_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram370_right 0 0 5 8 (-53751889668118) true).map Grid.toRows)
private def box36653_15_gram384_right : Option (Grid 11) := box36653_15_gram384_rightRows.map Grid.ofRows
private theorem box36653_15_gram384_right_eq : splitChild? row36653Orientation.signs box36653_15_gram370_right 0 0 5 8 (-53751889668118) true = box36653_15_gram384_right := by decide +kernel

private theorem box36653_15_gram385_run : box36653_15_gram384_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram384_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram384_left

private def box36653_15_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram384_left 0 0 0 5 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram385_left : Option (Grid 11) := box36653_15_gram385_leftRows.map Grid.ofRows
private theorem box36653_15_gram385_left_eq : splitChild? row36653Orientation.signs box36653_15_gram384_left 0 0 0 5 (127423732327198) false = box36653_15_gram385_left := by decide +kernel

private def box36653_15_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram384_left 0 0 0 5 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram385_right : Option (Grid 11) := box36653_15_gram385_rightRows.map Grid.ofRows
private theorem box36653_15_gram385_right_eq : splitChild? row36653Orientation.signs box36653_15_gram384_left 0 0 0 5 (127423732327198) true = box36653_15_gram385_right := by decide +kernel

private theorem box36653_15_gram386_run : box36653_15_gram385_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram385_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram385_left

private def box36653_15_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram385_left 0 0 0 8 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram386_left : Option (Grid 11) := box36653_15_gram386_leftRows.map Grid.ofRows
private theorem box36653_15_gram386_left_eq : splitChild? row36653Orientation.signs box36653_15_gram385_left 0 0 0 8 (78309170554478) false = box36653_15_gram386_left := by decide +kernel

private def box36653_15_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram385_left 0 0 0 8 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram386_right : Option (Grid 11) := box36653_15_gram386_rightRows.map Grid.ofRows
private theorem box36653_15_gram386_right_eq : splitChild? row36653Orientation.signs box36653_15_gram385_left 0 0 0 8 (78309170554478) true = box36653_15_gram386_right := by decide +kernel

private def box36653_15_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram386_left.bind (run row36653Orientation.signs 6 0xa052a285a083408182508150))).map Grid.toRows)
private def box36653_15_gram387_run0 : Option (Grid 11) := box36653_15_gram387_run0Rows.map Grid.ofRows
private theorem box36653_15_gram387_run0_eq : (box36653_15_gram386_left.bind (run row36653Orientation.signs 6 0xa052a285a083408182508150)) = box36653_15_gram387_run0 := by decide +kernel

private theorem box36653_15_gram387_run : box36653_15_gram386_left.bind (run row36653Orientation.signs 6 0xa052a285a083408182508150) = box36653_15_gram387_run0 :=
  box36653_15_gram387_run0_eq

private def box36653_15_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram387_run0 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram387_left : Option (Grid 11) := box36653_15_gram387_leftRows.map Grid.ofRows
private theorem box36653_15_gram387_left_eq : splitChild? row36653Orientation.signs box36653_15_gram387_run0 0 0 5 8 (-78309170554478) false = box36653_15_gram387_left := by decide +kernel

private def box36653_15_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram387_run0 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram387_right : Option (Grid 11) := box36653_15_gram387_rightRows.map Grid.ofRows
private theorem box36653_15_gram387_right_eq : splitChild? row36653Orientation.signs box36653_15_gram387_run0 0 0 5 8 (-78309170554478) true = box36653_15_gram387_right := by decide +kernel

private def box36653_15_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram387_left.bind (run row36653Orientation.signs 8 0x31a0a380a180318080a5a083a380a085))).map Grid.toRows)
private def box36653_15_gram388_run0 : Option (Grid 11) := box36653_15_gram388_run0Rows.map Grid.ofRows
private theorem box36653_15_gram388_run0_eq : (box36653_15_gram387_left.bind (run row36653Orientation.signs 8 0x31a0a380a180318080a5a083a380a085)) = box36653_15_gram388_run0 := by decide +kernel

private theorem box36653_15_gram388_run : box36653_15_gram387_left.bind (run row36653Orientation.signs 8 0x31a0a380a180318080a5a083a380a085) = box36653_15_gram388_run0 :=
  box36653_15_gram388_run0_eq

def box36653_15_gram388 : Tree 11 := .close 8 0x31a0a380a180318080a5a083a380a085
private theorem box36653_15_gram388_checked : box36653_15_gram388.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram387_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram388_run (by decide +kernel)

private def box36653_15_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram387_right.bind (run row36653Orientation.signs 8 0xa083a340405154804380a08540515480))).map Grid.toRows)
private def box36653_15_gram389_run0 : Option (Grid 11) := box36653_15_gram389_run0Rows.map Grid.ofRows
private theorem box36653_15_gram389_run0_eq : (box36653_15_gram387_right.bind (run row36653Orientation.signs 8 0xa083a340405154804380a08540515480)) = box36653_15_gram389_run0 := by decide +kernel

private theorem box36653_15_gram389_run : box36653_15_gram387_right.bind (run row36653Orientation.signs 8 0xa083a340405154804380a08540515480) = box36653_15_gram389_run0 :=
  box36653_15_gram389_run0_eq

def box36653_15_gram389 : Tree 11 := .close 8 0xa083a340405154804380a08540515480
private theorem box36653_15_gram389_checked : box36653_15_gram389.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram387_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram389_run (by decide +kernel)

def box36653_15_gram387 : Tree 11 := .split 6 0xa052a285a083408182508150 5 8 (-78309170554478) box36653_15_gram388 box36653_15_gram389
private theorem box36653_15_gram387_checked : box36653_15_gram387.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram386_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram387_run box36653_15_gram387_left_eq box36653_15_gram387_right_eq box36653_15_gram388_checked box36653_15_gram389_checked

private def box36653_15_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram386_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_15_gram390_run0 : Option (Grid 11) := box36653_15_gram390_run0Rows.map Grid.ofRows
private theorem box36653_15_gram390_run0_eq : (box36653_15_gram386_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_15_gram390_run0 := by decide +kernel

private theorem box36653_15_gram390_run : box36653_15_gram386_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_15_gram390_run0 :=
  box36653_15_gram390_run0_eq

private def box36653_15_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram390_run0 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram390_left : Option (Grid 11) := box36653_15_gram390_leftRows.map Grid.ofRows
private theorem box36653_15_gram390_left_eq : splitChild? row36653Orientation.signs box36653_15_gram390_run0 0 0 5 8 (-78309170554478) false = box36653_15_gram390_left := by decide +kernel

private def box36653_15_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram390_run0 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram390_right : Option (Grid 11) := box36653_15_gram390_rightRows.map Grid.ofRows
private theorem box36653_15_gram390_right_eq : splitChild? row36653Orientation.signs box36653_15_gram390_run0 0 0 5 8 (-78309170554478) true = box36653_15_gram390_right := by decide +kernel

private def box36653_15_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram390_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250))).map Grid.toRows)
private def box36653_15_gram391_run0 : Option (Grid 11) := box36653_15_gram391_run0Rows.map Grid.ofRows
private theorem box36653_15_gram391_run0_eq : (box36653_15_gram390_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250)) = box36653_15_gram391_run0 := by decide +kernel

private theorem box36653_15_gram391_run : box36653_15_gram390_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250) = box36653_15_gram391_run0 :=
  box36653_15_gram391_run0_eq

def box36653_15_gram391 : Tree 11 := .close 8 0x80a5a083a350a085a052a28553808250
private theorem box36653_15_gram391_checked : box36653_15_gram391.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram390_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram391_run (by decide +kernel)

private def box36653_15_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram390_right.bind (run row36653Orientation.signs 8 0xa083a340a085a083a052405154804380a285408182508150))).map Grid.toRows)
private def box36653_15_gram392_run0 : Option (Grid 11) := box36653_15_gram392_run0Rows.map Grid.ofRows
private theorem box36653_15_gram392_run0_eq : (box36653_15_gram390_right.bind (run row36653Orientation.signs 8 0xa083a340a085a083a052405154804380a285408182508150)) = box36653_15_gram392_run0 := by decide +kernel

private def box36653_15_gram392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram392_run0.bind (run row36653Orientation.signs 4 0xa083a340a085a083))).map Grid.toRows)
private def box36653_15_gram392_run8 : Option (Grid 11) := box36653_15_gram392_run8Rows.map Grid.ofRows
private theorem box36653_15_gram392_run8_eq : (box36653_15_gram392_run0.bind (run row36653Orientation.signs 4 0xa083a340a085a083)) = box36653_15_gram392_run8 := by decide +kernel

private theorem box36653_15_gram392_run : box36653_15_gram390_right.bind (run row36653Orientation.signs 12 0xa083a340a085a083a052405154804380a285408182508150) = box36653_15_gram392_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa083a340a085a083a052405154804380a285408182508150 box36653_15_gram392_run0_eq (box36653_15_gram392_run8_eq)

def box36653_15_gram392 : Tree 11 := .close 12 0xa083a340a085a083a052405154804380a285408182508150
private theorem box36653_15_gram392_checked : box36653_15_gram392.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram390_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram392_run (by decide +kernel)

def box36653_15_gram390 : Tree 11 := .split 3 0x531031808150 5 8 (-78309170554478) box36653_15_gram391 box36653_15_gram392
private theorem box36653_15_gram390_checked : box36653_15_gram390.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram386_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram390_run box36653_15_gram390_left_eq box36653_15_gram390_right_eq box36653_15_gram391_checked box36653_15_gram392_checked

def box36653_15_gram386 : Tree 11 := .split 0 0x0 0 8 (78309170554478) box36653_15_gram387 box36653_15_gram390
private theorem box36653_15_gram386_checked : box36653_15_gram386.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram385_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram386_run box36653_15_gram386_left_eq box36653_15_gram386_right_eq box36653_15_gram387_checked box36653_15_gram390_checked

private def box36653_15_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram385_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_15_gram393_run0 : Option (Grid 11) := box36653_15_gram393_run0Rows.map Grid.ofRows
private theorem box36653_15_gram393_run0_eq : (box36653_15_gram385_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_15_gram393_run0 := by decide +kernel

private theorem box36653_15_gram393_run : box36653_15_gram385_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_15_gram393_run0 :=
  box36653_15_gram393_run0_eq

private def box36653_15_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram393_run0 0 0 0 8 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram393_left : Option (Grid 11) := box36653_15_gram393_leftRows.map Grid.ofRows
private theorem box36653_15_gram393_left_eq : splitChild? row36653Orientation.signs box36653_15_gram393_run0 0 0 0 8 (78309170554478) false = box36653_15_gram393_left := by decide +kernel

private def box36653_15_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram393_run0 0 0 0 8 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram393_right : Option (Grid 11) := box36653_15_gram393_rightRows.map Grid.ofRows
private theorem box36653_15_gram393_right_eq : splitChild? row36653Orientation.signs box36653_15_gram393_run0 0 0 0 8 (78309170554478) true = box36653_15_gram393_right := by decide +kernel

private def box36653_15_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram393_left.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150))).map Grid.toRows)
private def box36653_15_gram394_run0 : Option (Grid 11) := box36653_15_gram394_run0Rows.map Grid.ofRows
private theorem box36653_15_gram394_run0_eq : (box36653_15_gram393_left.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150)) = box36653_15_gram394_run0 := by decide +kernel

private theorem box36653_15_gram394_run : box36653_15_gram393_left.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150) = box36653_15_gram394_run0 :=
  box36653_15_gram394_run0_eq

private def box36653_15_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram394_run0 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram394_left : Option (Grid 11) := box36653_15_gram394_leftRows.map Grid.ofRows
private theorem box36653_15_gram394_left_eq : splitChild? row36653Orientation.signs box36653_15_gram394_run0 0 0 5 8 (-78309170554478) false = box36653_15_gram394_left := by decide +kernel

private def box36653_15_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram394_run0 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram394_right : Option (Grid 11) := box36653_15_gram394_rightRows.map Grid.ofRows
private theorem box36653_15_gram394_right_eq : splitChild? row36653Orientation.signs box36653_15_gram394_run0 0 0 5 8 (-78309170554478) true = box36653_15_gram394_right := by decide +kernel

private theorem box36653_15_gram395_run : box36653_15_gram394_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram394_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram394_left

private def box36653_15_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram394_left 0 0 0 5 (139702372770378) false).map Grid.toRows)
private def box36653_15_gram395_left : Option (Grid 11) := box36653_15_gram395_leftRows.map Grid.ofRows
private theorem box36653_15_gram395_left_eq : splitChild? row36653Orientation.signs box36653_15_gram394_left 0 0 0 5 (139702372770378) false = box36653_15_gram395_left := by decide +kernel

private def box36653_15_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram394_left 0 0 0 5 (139702372770378) true).map Grid.toRows)
private def box36653_15_gram395_right : Option (Grid 11) := box36653_15_gram395_rightRows.map Grid.ofRows
private theorem box36653_15_gram395_right_eq : splitChild? row36653Orientation.signs box36653_15_gram394_left 0 0 0 5 (139702372770378) true = box36653_15_gram395_right := by decide +kernel

private def box36653_15_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram395_left.bind (run row36653Orientation.signs 5 0x80a5a083a350a0855380))).map Grid.toRows)
private def box36653_15_gram396_run0 : Option (Grid 11) := box36653_15_gram396_run0Rows.map Grid.ofRows
private theorem box36653_15_gram396_run0_eq : (box36653_15_gram395_left.bind (run row36653Orientation.signs 5 0x80a5a083a350a0855380)) = box36653_15_gram396_run0 := by decide +kernel

private theorem box36653_15_gram396_run : box36653_15_gram395_left.bind (run row36653Orientation.signs 5 0x80a5a083a350a0855380) = box36653_15_gram396_run0 :=
  box36653_15_gram396_run0_eq

def box36653_15_gram396 : Tree 11 := .close 5 0x80a5a083a350a0855380
private theorem box36653_15_gram396_checked : box36653_15_gram396.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram395_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram396_run (by decide +kernel)

private def box36653_15_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram395_right.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250))).map Grid.toRows)
private def box36653_15_gram397_run0 : Option (Grid 11) := box36653_15_gram397_run0Rows.map Grid.ofRows
private theorem box36653_15_gram397_run0_eq : (box36653_15_gram395_right.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250)) = box36653_15_gram397_run0 := by decide +kernel

private theorem box36653_15_gram397_run : box36653_15_gram395_right.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250) = box36653_15_gram397_run0 :=
  box36653_15_gram397_run0_eq

def box36653_15_gram397 : Tree 11 := .close 7 0x853053a8a365a685658253808250
private theorem box36653_15_gram397_checked : box36653_15_gram397.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram395_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram397_run (by decide +kernel)

def box36653_15_gram395 : Tree 11 := .split 0 0x0 0 5 (139702372770378) box36653_15_gram396 box36653_15_gram397
private theorem box36653_15_gram395_checked : box36653_15_gram395.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram394_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram395_run box36653_15_gram395_left_eq box36653_15_gram395_right_eq box36653_15_gram396_checked box36653_15_gram397_checked

private def box36653_15_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram394_right.bind (run row36653Orientation.signs 8 0x436264324231438031806450325081503150215053a860a850a880a5a083a6434380a3404051548043803210a08565824251405154805380))).map Grid.toRows)
private def box36653_15_gram398_run0 : Option (Grid 11) := box36653_15_gram398_run0Rows.map Grid.ofRows
private theorem box36653_15_gram398_run0_eq : (box36653_15_gram394_right.bind (run row36653Orientation.signs 8 0x436264324231438031806450325081503150215053a860a850a880a5a083a6434380a3404051548043803210a08565824251405154805380)) = box36653_15_gram398_run0 := by decide +kernel

private def box36653_15_gram398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram398_run0.bind (run row36653Orientation.signs 8 0x436264324231438031806450325081503150215053a860a850a880a5a083a6434380a34040515480))).map Grid.toRows)
private def box36653_15_gram398_run8 : Option (Grid 11) := box36653_15_gram398_run8Rows.map Grid.ofRows
private theorem box36653_15_gram398_run8_eq : (box36653_15_gram398_run0.bind (run row36653Orientation.signs 8 0x436264324231438031806450325081503150215053a860a850a880a5a083a6434380a34040515480)) = box36653_15_gram398_run8 := by decide +kernel

private def box36653_15_gram398_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram398_run8.bind (run row36653Orientation.signs 8 0x436264324231438031806450325081503150215053a860a8))).map Grid.toRows)
private def box36653_15_gram398_run16 : Option (Grid 11) := box36653_15_gram398_run16Rows.map Grid.ofRows
private theorem box36653_15_gram398_run16_eq : (box36653_15_gram398_run8.bind (run row36653Orientation.signs 8 0x436264324231438031806450325081503150215053a860a8)) = box36653_15_gram398_run16 := by decide +kernel

private def box36653_15_gram398_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram398_run16.bind (run row36653Orientation.signs 4 0x4362643242314380))).map Grid.toRows)
private def box36653_15_gram398_run24 : Option (Grid 11) := box36653_15_gram398_run24Rows.map Grid.ofRows
private theorem box36653_15_gram398_run24_eq : (box36653_15_gram398_run16.bind (run row36653Orientation.signs 4 0x4362643242314380)) = box36653_15_gram398_run24 := by decide +kernel

private theorem box36653_15_gram398_run : box36653_15_gram394_right.bind (run row36653Orientation.signs 28 0x436264324231438031806450325081503150215053a860a850a880a5a083a6434380a3404051548043803210a08565824251405154805380) = box36653_15_gram398_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x436264324231438031806450325081503150215053a860a850a880a5a083a6434380a3404051548043803210a08565824251405154805380 box36653_15_gram398_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x436264324231438031806450325081503150215053a860a850a880a5a083a6434380a34040515480 box36653_15_gram398_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x436264324231438031806450325081503150215053a860a8 box36653_15_gram398_run16_eq (box36653_15_gram398_run24_eq)))

def box36653_15_gram398 : Tree 11 := .close 28 0x436264324231438031806450325081503150215053a860a850a880a5a083a6434380a3404051548043803210a08565824251405154805380
private theorem box36653_15_gram398_checked : box36653_15_gram398.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram394_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram398_run (by decide +kernel)

def box36653_15_gram394 : Tree 11 := .split 6 0xa0525310a285318082508150 5 8 (-78309170554478) box36653_15_gram395 box36653_15_gram398
private theorem box36653_15_gram394_checked : box36653_15_gram394.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram393_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram394_run box36653_15_gram394_left_eq box36653_15_gram394_right_eq box36653_15_gram395_checked box36653_15_gram398_checked

private def box36653_15_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram393_right.bind (run row36653Orientation.signs 4 0x5310438031808150))).map Grid.toRows)
private def box36653_15_gram399_run0 : Option (Grid 11) := box36653_15_gram399_run0Rows.map Grid.ofRows
private theorem box36653_15_gram399_run0_eq : (box36653_15_gram393_right.bind (run row36653Orientation.signs 4 0x5310438031808150)) = box36653_15_gram399_run0 := by decide +kernel

private theorem box36653_15_gram399_run : box36653_15_gram393_right.bind (run row36653Orientation.signs 4 0x5310438031808150) = box36653_15_gram399_run0 :=
  box36653_15_gram399_run0_eq

private def box36653_15_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram399_run0 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram399_left : Option (Grid 11) := box36653_15_gram399_leftRows.map Grid.ofRows
private theorem box36653_15_gram399_left_eq : splitChild? row36653Orientation.signs box36653_15_gram399_run0 0 0 5 8 (-78309170554478) false = box36653_15_gram399_left := by decide +kernel

private def box36653_15_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram399_run0 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram399_right : Option (Grid 11) := box36653_15_gram399_rightRows.map Grid.ofRows
private theorem box36653_15_gram399_right_eq : splitChild? row36653Orientation.signs box36653_15_gram399_run0 0 0 5 8 (-78309170554478) true = box36653_15_gram399_right := by decide +kernel

private def box36653_15_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram399_left.bind (run row36653Orientation.signs 5 0xa085a052a28553808250))).map Grid.toRows)
private def box36653_15_gram400_run0 : Option (Grid 11) := box36653_15_gram400_run0Rows.map Grid.ofRows
private theorem box36653_15_gram400_run0_eq : (box36653_15_gram399_left.bind (run row36653Orientation.signs 5 0xa085a052a28553808250)) = box36653_15_gram400_run0 := by decide +kernel

private theorem box36653_15_gram400_run : box36653_15_gram399_left.bind (run row36653Orientation.signs 5 0xa085a052a28553808250) = box36653_15_gram400_run0 :=
  box36653_15_gram400_run0_eq

private def box36653_15_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram400_run0 0 0 0 5 (139702372770378) false).map Grid.toRows)
private def box36653_15_gram400_left : Option (Grid 11) := box36653_15_gram400_leftRows.map Grid.ofRows
private theorem box36653_15_gram400_left_eq : splitChild? row36653Orientation.signs box36653_15_gram400_run0 0 0 0 5 (139702372770378) false = box36653_15_gram400_left := by decide +kernel

private def box36653_15_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram400_run0 0 0 0 5 (139702372770378) true).map Grid.toRows)
private def box36653_15_gram400_right : Option (Grid 11) := box36653_15_gram400_rightRows.map Grid.ofRows
private theorem box36653_15_gram400_right_eq : splitChild? row36653Orientation.signs box36653_15_gram400_run0 0 0 0 5 (139702372770378) true = box36653_15_gram400_right := by decide +kernel

private def box36653_15_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram400_left.bind (run row36653Orientation.signs 4 0x80a5a083a350a085))).map Grid.toRows)
private def box36653_15_gram401_run0 : Option (Grid 11) := box36653_15_gram401_run0Rows.map Grid.ofRows
private theorem box36653_15_gram401_run0_eq : (box36653_15_gram400_left.bind (run row36653Orientation.signs 4 0x80a5a083a350a085)) = box36653_15_gram401_run0 := by decide +kernel

private theorem box36653_15_gram401_run : box36653_15_gram400_left.bind (run row36653Orientation.signs 4 0x80a5a083a350a085) = box36653_15_gram401_run0 :=
  box36653_15_gram401_run0_eq

def box36653_15_gram401 : Tree 11 := .close 4 0x80a5a083a350a085
private theorem box36653_15_gram401_checked : box36653_15_gram401.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram400_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram401_run (by decide +kernel)

private def box36653_15_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram400_right.bind (run row36653Orientation.signs 8 0x83a0a380a35080a5a085a0835380a350))).map Grid.toRows)
private def box36653_15_gram402_run0 : Option (Grid 11) := box36653_15_gram402_run0Rows.map Grid.ofRows
private theorem box36653_15_gram402_run0_eq : (box36653_15_gram400_right.bind (run row36653Orientation.signs 8 0x83a0a380a35080a5a085a0835380a350)) = box36653_15_gram402_run0 := by decide +kernel

private theorem box36653_15_gram402_run : box36653_15_gram400_right.bind (run row36653Orientation.signs 8 0x83a0a380a35080a5a085a0835380a350) = box36653_15_gram402_run0 :=
  box36653_15_gram402_run0_eq

def box36653_15_gram402 : Tree 11 := .close 8 0x83a0a380a35080a5a085a0835380a350
private theorem box36653_15_gram402_checked : box36653_15_gram402.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram400_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram402_run (by decide +kernel)

def box36653_15_gram400 : Tree 11 := .split 5 0xa085a052a28553808250 0 5 (139702372770378) box36653_15_gram401 box36653_15_gram402
private theorem box36653_15_gram400_checked : box36653_15_gram400.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram399_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram400_run box36653_15_gram400_left_eq box36653_15_gram400_right_eq box36653_15_gram401_checked box36653_15_gram402_checked

private def box36653_15_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram399_right.bind (run row36653Orientation.signs 5 0xa085a052a28553808250))).map Grid.toRows)
private def box36653_15_gram403_run0 : Option (Grid 11) := box36653_15_gram403_run0Rows.map Grid.ofRows
private theorem box36653_15_gram403_run0_eq : (box36653_15_gram399_right.bind (run row36653Orientation.signs 5 0xa085a052a28553808250)) = box36653_15_gram403_run0 := by decide +kernel

private theorem box36653_15_gram403_run : box36653_15_gram399_right.bind (run row36653Orientation.signs 5 0xa085a052a28553808250) = box36653_15_gram403_run0 :=
  box36653_15_gram403_run0_eq

private def box36653_15_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram403_run0 0 0 0 5 (139702372770378) false).map Grid.toRows)
private def box36653_15_gram403_left : Option (Grid 11) := box36653_15_gram403_leftRows.map Grid.ofRows
private theorem box36653_15_gram403_left_eq : splitChild? row36653Orientation.signs box36653_15_gram403_run0 0 0 0 5 (139702372770378) false = box36653_15_gram403_left := by decide +kernel

private def box36653_15_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram403_run0 0 0 0 5 (139702372770378) true).map Grid.toRows)
private def box36653_15_gram403_right : Option (Grid 11) := box36653_15_gram403_rightRows.map Grid.ofRows
private theorem box36653_15_gram403_right_eq : splitChild? row36653Orientation.signs box36653_15_gram403_run0 0 0 0 5 (139702372770378) true = box36653_15_gram403_right := by decide +kernel

private def box36653_15_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram403_left.bind (run row36653Orientation.signs 5 0x80a5a083a350a0855380))).map Grid.toRows)
private def box36653_15_gram404_run0 : Option (Grid 11) := box36653_15_gram404_run0Rows.map Grid.ofRows
private theorem box36653_15_gram404_run0_eq : (box36653_15_gram403_left.bind (run row36653Orientation.signs 5 0x80a5a083a350a0855380)) = box36653_15_gram404_run0 := by decide +kernel

private theorem box36653_15_gram404_run : box36653_15_gram403_left.bind (run row36653Orientation.signs 5 0x80a5a083a350a0855380) = box36653_15_gram404_run0 :=
  box36653_15_gram404_run0_eq

def box36653_15_gram404 : Tree 11 := .close 5 0x80a5a083a350a0855380
private theorem box36653_15_gram404_checked : box36653_15_gram404.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram403_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram404_run (by decide +kernel)

private def box36653_15_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram403_right.bind (run row36653Orientation.signs 7 0x80a5a083a340a0834081a3508150))).map Grid.toRows)
private def box36653_15_gram405_run0 : Option (Grid 11) := box36653_15_gram405_run0Rows.map Grid.ofRows
private theorem box36653_15_gram405_run0_eq : (box36653_15_gram403_right.bind (run row36653Orientation.signs 7 0x80a5a083a340a0834081a3508150)) = box36653_15_gram405_run0 := by decide +kernel

private theorem box36653_15_gram405_run : box36653_15_gram403_right.bind (run row36653Orientation.signs 7 0x80a5a083a340a0834081a3508150) = box36653_15_gram405_run0 :=
  box36653_15_gram405_run0_eq

def box36653_15_gram405 : Tree 11 := .close 7 0x80a5a083a340a0834081a3508150
private theorem box36653_15_gram405_checked : box36653_15_gram405.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram403_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram405_run (by decide +kernel)

def box36653_15_gram403 : Tree 11 := .split 5 0xa085a052a28553808250 0 5 (139702372770378) box36653_15_gram404 box36653_15_gram405
private theorem box36653_15_gram403_checked : box36653_15_gram403.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram399_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram403_run box36653_15_gram403_left_eq box36653_15_gram403_right_eq box36653_15_gram404_checked box36653_15_gram405_checked

def box36653_15_gram399 : Tree 11 := .split 4 0x5310438031808150 5 8 (-78309170554478) box36653_15_gram400 box36653_15_gram403
private theorem box36653_15_gram399_checked : box36653_15_gram399.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram393_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram399_run box36653_15_gram399_left_eq box36653_15_gram399_right_eq box36653_15_gram400_checked box36653_15_gram403_checked

def box36653_15_gram393 : Tree 11 := .split 2 0x40512150 0 8 (78309170554478) box36653_15_gram394 box36653_15_gram399
private theorem box36653_15_gram393_checked : box36653_15_gram393.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram385_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram393_run box36653_15_gram393_left_eq box36653_15_gram393_right_eq box36653_15_gram394_checked box36653_15_gram399_checked

def box36653_15_gram385 : Tree 11 := .split 0 0x0 0 5 (127423732327198) box36653_15_gram386 box36653_15_gram393
private theorem box36653_15_gram385_checked : box36653_15_gram385.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram384_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram385_run box36653_15_gram385_left_eq box36653_15_gram385_right_eq box36653_15_gram386_checked box36653_15_gram393_checked

private theorem box36653_15_gram406_run : box36653_15_gram384_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram384_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram384_right

private def box36653_15_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram384_right 0 0 0 5 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram406_left : Option (Grid 11) := box36653_15_gram406_leftRows.map Grid.ofRows
private theorem box36653_15_gram406_left_eq : splitChild? row36653Orientation.signs box36653_15_gram384_right 0 0 0 5 (127423732327198) false = box36653_15_gram406_left := by decide +kernel

private def box36653_15_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram384_right 0 0 0 5 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram406_right : Option (Grid 11) := box36653_15_gram406_rightRows.map Grid.ofRows
private theorem box36653_15_gram406_right_eq : splitChild? row36653Orientation.signs box36653_15_gram384_right 0 0 0 5 (127423732327198) true = box36653_15_gram406_right := by decide +kernel

private def box36653_15_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram406_left.bind (run row36653Orientation.signs 8 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a2403240542042636432438032404263643254a14251405154a04380a15032404286a152a052643254a14251405154a04380a24032404286a154405164a054a0a0834380a340a08354a14251405154804380a152a052603240515480a2854051548082502150))).map Grid.toRows)
private def box36653_15_gram407_run0 : Option (Grid 11) := box36653_15_gram407_run0Rows.map Grid.ofRows
private theorem box36653_15_gram407_run0_eq : (box36653_15_gram406_left.bind (run row36653Orientation.signs 8 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a2403240542042636432438032404263643254a14251405154a04380a15032404286a152a052643254a14251405154a04380a24032404286a154405164a054a0a0834380a340a08354a14251405154804380a152a052603240515480a2854051548082502150)) = box36653_15_gram407_run0 := by decide +kernel

private def box36653_15_gram407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram407_run0.bind (run row36653Orientation.signs 8 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a2403240542042636432438032404263643254a14251405154a04380a15032404286a152a052643254a14251405154a04380a24032404286a154405164a054a0a0834380a340a08354a14251405154804380a152a052))).map Grid.toRows)
private def box36653_15_gram407_run8 : Option (Grid 11) := box36653_15_gram407_run8Rows.map Grid.ofRows
private theorem box36653_15_gram407_run8_eq : (box36653_15_gram407_run0.bind (run row36653Orientation.signs 8 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a2403240542042636432438032404263643254a14251405154a04380a15032404286a152a052643254a14251405154a04380a24032404286a154405164a054a0a0834380a340a08354a14251405154804380a152a052)) = box36653_15_gram407_run8 := by decide +kernel

private def box36653_15_gram407_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram407_run8.bind (run row36653Orientation.signs 8 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a2403240542042636432438032404263643254a14251405154a04380a15032404286a152a052643254a14251405154a04380a24032404286a154405164a054a0a0834380a340))).map Grid.toRows)
private def box36653_15_gram407_run16 : Option (Grid 11) := box36653_15_gram407_run16Rows.map Grid.ofRows
private theorem box36653_15_gram407_run16_eq : (box36653_15_gram407_run8.bind (run row36653Orientation.signs 8 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a2403240542042636432438032404263643254a14251405154a04380a15032404286a152a052643254a14251405154a04380a24032404286a154405164a054a0a0834380a340)) = box36653_15_gram407_run16 := by decide +kernel

private def box36653_15_gram407_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram407_run16.bind (run row36653Orientation.signs 8 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a2403240542042636432438032404263643254a14251405154a04380a15032404286a152a052643254a14251405154a04380a2403240))).map Grid.toRows)
private def box36653_15_gram407_run24 : Option (Grid 11) := box36653_15_gram407_run24Rows.map Grid.ofRows
private theorem box36653_15_gram407_run24_eq : (box36653_15_gram407_run16.bind (run row36653Orientation.signs 8 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a2403240542042636432438032404263643254a14251405154a04380a15032404286a152a052643254a14251405154a04380a2403240)) = box36653_15_gram407_run24 := by decide +kernel

private def box36653_15_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram407_run24.bind (run row36653Orientation.signs 8 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a2403240542042636432438032404263643254a14251405154a04380a15032404286a152a052))).map Grid.toRows)
private def box36653_15_gram407_run32 : Option (Grid 11) := box36653_15_gram407_run32Rows.map Grid.ofRows
private theorem box36653_15_gram407_run32_eq : (box36653_15_gram407_run24.bind (run row36653Orientation.signs 8 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a2403240542042636432438032404263643254a14251405154a04380a15032404286a152a052)) = box36653_15_gram407_run32 := by decide +kernel

private def box36653_15_gram407_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram407_run32.bind (run row36653Orientation.signs 8 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a2403240542042636432438032404263643254a14251))).map Grid.toRows)
private def box36653_15_gram407_run40 : Option (Grid 11) := box36653_15_gram407_run40Rows.map Grid.ofRows
private theorem box36653_15_gram407_run40_eq : (box36653_15_gram407_run32.bind (run row36653Orientation.signs 8 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a2403240542042636432438032404263643254a14251)) = box36653_15_gram407_run40 := by decide +kernel

private def box36653_15_gram407_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram407_run40.bind (run row36653Orientation.signs 8 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a24032405420))).map Grid.toRows)
private def box36653_15_gram407_run48 : Option (Grid 11) := box36653_15_gram407_run48Rows.map Grid.ofRows
private theorem box36653_15_gram407_run48_eq : (box36653_15_gram407_run40.bind (run row36653Orientation.signs 8 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a24032405420)) = box36653_15_gram407_run48 := by decide +kernel

private def box36653_15_gram407_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram407_run48.bind (run row36653Orientation.signs 8 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240))).map Grid.toRows)
private def box36653_15_gram407_run56 : Option (Grid 11) := box36653_15_gram407_run56Rows.map Grid.ofRows
private theorem box36653_15_gram407_run56_eq : (box36653_15_gram407_run48.bind (run row36653Orientation.signs 8 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240)) = box36653_15_gram407_run56 := by decide +kernel

private def box36653_15_gram407_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram407_run56.bind (run row36653Orientation.signs 8 0x21a5608442636432425140514380a2403240542021a542636432425140514380a240))).map Grid.toRows)
private def box36653_15_gram407_run64 : Option (Grid 11) := box36653_15_gram407_run64Rows.map Grid.ofRows
private theorem box36653_15_gram407_run64_eq : (box36653_15_gram407_run56.bind (run row36653Orientation.signs 8 0x21a5608442636432425140514380a2403240542021a542636432425140514380a240)) = box36653_15_gram407_run64 := by decide +kernel

private def box36653_15_gram407_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram407_run64.bind (run row36653Orientation.signs 8 0x21a5608442636432425140514380a2403240))).map Grid.toRows)
private def box36653_15_gram407_run72 : Option (Grid 11) := box36653_15_gram407_run72Rows.map Grid.ofRows
private theorem box36653_15_gram407_run72_eq : (box36653_15_gram407_run64.bind (run row36653Orientation.signs 8 0x21a5608442636432425140514380a2403240)) = box36653_15_gram407_run72 := by decide +kernel

private def box36653_15_gram407_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram407_run72.bind (run row36653Orientation.signs 1 0x21a5))).map Grid.toRows)
private def box36653_15_gram407_run80 : Option (Grid 11) := box36653_15_gram407_run80Rows.map Grid.ofRows
private theorem box36653_15_gram407_run80_eq : (box36653_15_gram407_run72.bind (run row36653Orientation.signs 1 0x21a5)) = box36653_15_gram407_run80 := by decide +kernel

private theorem box36653_15_gram407_run : box36653_15_gram406_left.bind (run row36653Orientation.signs 81 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a2403240542042636432438032404263643254a14251405154a04380a15032404286a152a052643254a14251405154a04380a24032404286a154405164a054a0a0834380a340a08354a14251405154804380a152a052603240515480a2854051548082502150) = box36653_15_gram407_run80 :=
  run_from_eq row36653Orientation.signs 8 73 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a2403240542042636432438032404263643254a14251405154a04380a15032404286a152a052643254a14251405154a04380a24032404286a154405164a054a0a0834380a340a08354a14251405154804380a152a052603240515480a2854051548082502150 box36653_15_gram407_run0_eq (run_from_eq row36653Orientation.signs 8 65 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a2403240542042636432438032404263643254a14251405154a04380a15032404286a152a052643254a14251405154a04380a24032404286a154405164a054a0a0834380a340a08354a14251405154804380a152a052 box36653_15_gram407_run8_eq (run_from_eq row36653Orientation.signs 8 57 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a2403240542042636432438032404263643254a14251405154a04380a15032404286a152a052643254a14251405154a04380a24032404286a154405164a054a0a0834380a340 box36653_15_gram407_run16_eq (run_from_eq row36653Orientation.signs 8 49 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a2403240542042636432438032404263643254a14251405154a04380a15032404286a152a052643254a14251405154a04380a2403240 box36653_15_gram407_run24_eq (run_from_eq row36653Orientation.signs 8 41 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a2403240542042636432438032404263643254a14251405154a04380a15032404286a152a052 box36653_15_gram407_run32_eq (run_from_eq row36653Orientation.signs 8 33 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a2403240542042636432438032404263643254a14251 box36653_15_gram407_run40_eq (run_from_eq row36653Orientation.signs 8 25 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a24032405420 box36653_15_gram407_run48_eq (run_from_eq row36653Orientation.signs 8 17 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240 box36653_15_gram407_run56_eq (run_from_eq row36653Orientation.signs 8 9 0x21a5608442636432425140514380a2403240542021a542636432425140514380a240 box36653_15_gram407_run64_eq (run_from_eq row36653Orientation.signs 8 1 0x21a5608442636432425140514380a2403240 box36653_15_gram407_run72_eq (box36653_15_gram407_run80_eq))))))))))

private def box36653_15_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram407_run80 0 0 0 8 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram407_left : Option (Grid 11) := box36653_15_gram407_leftRows.map Grid.ofRows
private theorem box36653_15_gram407_left_eq : splitChild? row36653Orientation.signs box36653_15_gram407_run80 0 0 0 8 (78309170554478) false = box36653_15_gram407_left := by decide +kernel

private def box36653_15_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram407_run80 0 0 0 8 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram407_right : Option (Grid 11) := box36653_15_gram407_rightRows.map Grid.ofRows
private theorem box36653_15_gram407_right_eq : splitChild? row36653Orientation.signs box36653_15_gram407_run80 0 0 0 8 (78309170554478) true = box36653_15_gram407_right := by decide +kernel

private def box36653_15_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram407_left.bind (run row36653Orientation.signs 3 0x406242515420))).map Grid.toRows)
private def box36653_15_gram408_run0 : Option (Grid 11) := box36653_15_gram408_run0Rows.map Grid.ofRows
private theorem box36653_15_gram408_run0_eq : (box36653_15_gram407_left.bind (run row36653Orientation.signs 3 0x406242515420)) = box36653_15_gram408_run0 := by decide +kernel

private theorem box36653_15_gram408_run : box36653_15_gram407_left.bind (run row36653Orientation.signs 3 0x406242515420) = box36653_15_gram408_run0 :=
  box36653_15_gram408_run0_eq

def box36653_15_gram408 : Tree 11 := .close 3 0x406242515420
private theorem box36653_15_gram408_checked : box36653_15_gram408.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram407_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram408_run (by decide +kernel)

private def box36653_15_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram407_right.bind (run row36653Orientation.signs 3 0x406242515420))).map Grid.toRows)
private def box36653_15_gram409_run0 : Option (Grid 11) := box36653_15_gram409_run0Rows.map Grid.ofRows
private theorem box36653_15_gram409_run0_eq : (box36653_15_gram407_right.bind (run row36653Orientation.signs 3 0x406242515420)) = box36653_15_gram409_run0 := by decide +kernel

private theorem box36653_15_gram409_run : box36653_15_gram407_right.bind (run row36653Orientation.signs 3 0x406242515420) = box36653_15_gram409_run0 :=
  box36653_15_gram409_run0_eq

def box36653_15_gram409 : Tree 11 := .close 3 0x406242515420
private theorem box36653_15_gram409_checked : box36653_15_gram409.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram407_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram409_run (by decide +kernel)

def box36653_15_gram407 : Tree 11 := .split 81 0x21a5608442636432425140514380a2403240542021a542636432425140514380a24032405420426364324251405143803240542021a5426364324051a2403240542042636432438032404263643254a14251405154a04380a15032404286a152a052643254a14251405154a04380a24032404286a154405164a054a0a0834380a340a08354a14251405154804380a152a052603240515480a2854051548082502150 0 8 (78309170554478) box36653_15_gram408 box36653_15_gram409
private theorem box36653_15_gram407_checked : box36653_15_gram407.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram406_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram407_run box36653_15_gram407_left_eq box36653_15_gram407_right_eq box36653_15_gram408_checked box36653_15_gram409_checked

private def box36653_15_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram406_right.bind (run row36653Orientation.signs 8 0x64a0a083a340438040515480a05240515480a285405182502150))).map Grid.toRows)
private def box36653_15_gram410_run0 : Option (Grid 11) := box36653_15_gram410_run0Rows.map Grid.ofRows
private theorem box36653_15_gram410_run0_eq : (box36653_15_gram406_right.bind (run row36653Orientation.signs 8 0x64a0a083a340438040515480a05240515480a285405182502150)) = box36653_15_gram410_run0 := by decide +kernel

private def box36653_15_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram410_run0.bind (run row36653Orientation.signs 5 0x64a0a083a34043804051))).map Grid.toRows)
private def box36653_15_gram410_run8 : Option (Grid 11) := box36653_15_gram410_run8Rows.map Grid.ofRows
private theorem box36653_15_gram410_run8_eq : (box36653_15_gram410_run0.bind (run row36653Orientation.signs 5 0x64a0a083a34043804051)) = box36653_15_gram410_run8 := by decide +kernel

private theorem box36653_15_gram410_run : box36653_15_gram406_right.bind (run row36653Orientation.signs 13 0x64a0a083a340438040515480a05240515480a285405182502150) = box36653_15_gram410_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x64a0a083a340438040515480a05240515480a285405182502150 box36653_15_gram410_run0_eq (box36653_15_gram410_run8_eq)

private def box36653_15_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram410_run8 0 0 0 8 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram410_left : Option (Grid 11) := box36653_15_gram410_leftRows.map Grid.ofRows
private theorem box36653_15_gram410_left_eq : splitChild? row36653Orientation.signs box36653_15_gram410_run8 0 0 0 8 (78309170554478) false = box36653_15_gram410_left := by decide +kernel

private def box36653_15_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram410_run8 0 0 0 8 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram410_right : Option (Grid 11) := box36653_15_gram410_rightRows.map Grid.ofRows
private theorem box36653_15_gram410_right_eq : splitChild? row36653Orientation.signs box36653_15_gram410_run8 0 0 0 8 (78309170554478) true = box36653_15_gram410_right := by decide +kernel

private def box36653_15_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram410_left.bind (run row36653Orientation.signs 8 0x4062405254a142514051a150542060844263a152a052643254a143804250a2403240a1404286a08354a14251405154804380a18082508150))).map Grid.toRows)
private def box36653_15_gram411_run0 : Option (Grid 11) := box36653_15_gram411_run0Rows.map Grid.ofRows
private theorem box36653_15_gram411_run0_eq : (box36653_15_gram410_left.bind (run row36653Orientation.signs 8 0x4062405254a142514051a150542060844263a152a052643254a143804250a2403240a1404286a08354a14251405154804380a18082508150)) = box36653_15_gram411_run0 := by decide +kernel

private def box36653_15_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram411_run0.bind (run row36653Orientation.signs 8 0x4062405254a142514051a150542060844263a152a052643254a143804250a2403240a1404286a083))).map Grid.toRows)
private def box36653_15_gram411_run8 : Option (Grid 11) := box36653_15_gram411_run8Rows.map Grid.ofRows
private theorem box36653_15_gram411_run8_eq : (box36653_15_gram411_run0.bind (run row36653Orientation.signs 8 0x4062405254a142514051a150542060844263a152a052643254a143804250a2403240a1404286a083)) = box36653_15_gram411_run8 := by decide +kernel

private def box36653_15_gram411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram411_run8.bind (run row36653Orientation.signs 8 0x4062405254a142514051a150542060844263a152a0526432))).map Grid.toRows)
private def box36653_15_gram411_run16 : Option (Grid 11) := box36653_15_gram411_run16Rows.map Grid.ofRows
private theorem box36653_15_gram411_run16_eq : (box36653_15_gram411_run8.bind (run row36653Orientation.signs 8 0x4062405254a142514051a150542060844263a152a0526432)) = box36653_15_gram411_run16 := by decide +kernel

private def box36653_15_gram411_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram411_run16.bind (run row36653Orientation.signs 4 0x4062405254a14251))).map Grid.toRows)
private def box36653_15_gram411_run24 : Option (Grid 11) := box36653_15_gram411_run24Rows.map Grid.ofRows
private theorem box36653_15_gram411_run24_eq : (box36653_15_gram411_run16.bind (run row36653Orientation.signs 4 0x4062405254a14251)) = box36653_15_gram411_run24 := by decide +kernel

private theorem box36653_15_gram411_run : box36653_15_gram410_left.bind (run row36653Orientation.signs 28 0x4062405254a142514051a150542060844263a152a052643254a143804250a2403240a1404286a08354a14251405154804380a18082508150) = box36653_15_gram411_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x4062405254a142514051a150542060844263a152a052643254a143804250a2403240a1404286a08354a14251405154804380a18082508150 box36653_15_gram411_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x4062405254a142514051a150542060844263a152a052643254a143804250a2403240a1404286a083 box36653_15_gram411_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x4062405254a142514051a150542060844263a152a0526432 box36653_15_gram411_run16_eq (box36653_15_gram411_run24_eq)))

def box36653_15_gram411 : Tree 11 := .close 28 0x4062405254a142514051a150542060844263a152a052643254a143804250a2403240a1404286a08354a14251405154804380a18082508150
private theorem box36653_15_gram411_checked : box36653_15_gram411.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram410_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram411_run (by decide +kernel)

private def box36653_15_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram410_right.bind (run row36653Orientation.signs 8 0x50424051542042633240426364324251405154a0321042866483a0834380318082508150))).map Grid.toRows)
private def box36653_15_gram412_run0 : Option (Grid 11) := box36653_15_gram412_run0Rows.map Grid.ofRows
private theorem box36653_15_gram412_run0_eq : (box36653_15_gram410_right.bind (run row36653Orientation.signs 8 0x50424051542042633240426364324251405154a0321042866483a0834380318082508150)) = box36653_15_gram412_run0 := by decide +kernel

private def box36653_15_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram412_run0.bind (run row36653Orientation.signs 8 0x50424051542042633240426364324251405154a0))).map Grid.toRows)
private def box36653_15_gram412_run8 : Option (Grid 11) := box36653_15_gram412_run8Rows.map Grid.ofRows
private theorem box36653_15_gram412_run8_eq : (box36653_15_gram412_run0.bind (run row36653Orientation.signs 8 0x50424051542042633240426364324251405154a0)) = box36653_15_gram412_run8 := by decide +kernel

private def box36653_15_gram412_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram412_run8.bind (run row36653Orientation.signs 2 0x50424051))).map Grid.toRows)
private def box36653_15_gram412_run16 : Option (Grid 11) := box36653_15_gram412_run16Rows.map Grid.ofRows
private theorem box36653_15_gram412_run16_eq : (box36653_15_gram412_run8.bind (run row36653Orientation.signs 2 0x50424051)) = box36653_15_gram412_run16 := by decide +kernel

private theorem box36653_15_gram412_run : box36653_15_gram410_right.bind (run row36653Orientation.signs 18 0x50424051542042633240426364324251405154a0321042866483a0834380318082508150) = box36653_15_gram412_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x50424051542042633240426364324251405154a0321042866483a0834380318082508150 box36653_15_gram412_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x50424051542042633240426364324251405154a0 box36653_15_gram412_run8_eq (box36653_15_gram412_run16_eq))

def box36653_15_gram412 : Tree 11 := .close 18 0x50424051542042633240426364324251405154a0321042866483a0834380318082508150
private theorem box36653_15_gram412_checked : box36653_15_gram412.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram410_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram412_run (by decide +kernel)

def box36653_15_gram410 : Tree 11 := .split 13 0x64a0a083a340438040515480a05240515480a285405182502150 0 8 (78309170554478) box36653_15_gram411 box36653_15_gram412
private theorem box36653_15_gram410_checked : box36653_15_gram410.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram406_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram410_run box36653_15_gram410_left_eq box36653_15_gram410_right_eq box36653_15_gram411_checked box36653_15_gram412_checked

def box36653_15_gram406 : Tree 11 := .split 0 0x0 0 5 (127423732327198) box36653_15_gram407 box36653_15_gram410
private theorem box36653_15_gram406_checked : box36653_15_gram406.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram384_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram406_run box36653_15_gram406_left_eq box36653_15_gram406_right_eq box36653_15_gram407_checked box36653_15_gram410_checked

def box36653_15_gram384 : Tree 11 := .split 0 0x0 5 8 (-53751889668118) box36653_15_gram385 box36653_15_gram406
private theorem box36653_15_gram384_checked : box36653_15_gram384.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram370_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram384_run box36653_15_gram384_left_eq box36653_15_gram384_right_eq box36653_15_gram385_checked box36653_15_gram406_checked

def box36653_15_gram370 : Tree 11 := .split 0 0x0 0 8 (53751889668118) box36653_15_gram371 box36653_15_gram384
theorem box36653_15_gram370_checked : box36653_15_gram370.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram369_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram370_run box36653_15_gram370_left_eq box36653_15_gram370_right_eq box36653_15_gram371_checked box36653_15_gram384_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
