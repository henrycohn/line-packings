module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box11.Bounds

/-! # Gram checks for row 29424 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram37_left.bind (run row29424Orientation.signs 3 0x847287608130))).map Grid.toRows)
private def box29424_11_gram38_run0 : Option (Grid 12) := box29424_11_gram38_run0Rows.map Grid.ofRows
private theorem box29424_11_gram38_run0_eq : (box29424_11_gram37_left.bind (run row29424Orientation.signs 3 0x847287608130)) = box29424_11_gram38_run0 := by decide +kernel

private theorem box29424_11_gram38_run : box29424_11_gram37_left.bind (run row29424Orientation.signs 3 0x847287608130) = box29424_11_gram38_run0 :=
  box29424_11_gram38_run0_eq

private def box29424_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram38_run0 0 0 2 4 (-119588017216803) false).map Grid.toRows)
private def box29424_11_gram38_left : Option (Grid 12) := box29424_11_gram38_leftRows.map Grid.ofRows
private theorem box29424_11_gram38_left_eq : splitChild? row29424Orientation.signs box29424_11_gram38_run0 0 0 2 4 (-119588017216803) false = box29424_11_gram38_left := by decide +kernel

private def box29424_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram38_run0 0 0 2 4 (-119588017216803) true).map Grid.toRows)
private def box29424_11_gram38_right : Option (Grid 12) := box29424_11_gram38_rightRows.map Grid.ofRows
private theorem box29424_11_gram38_right_eq : splitChild? row29424Orientation.signs box29424_11_gram38_run0 0 0 2 4 (-119588017216803) true = box29424_11_gram38_right := by decide +kernel

private def box29424_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram38_left.bind (run row29424Orientation.signs 17 0x6174217471407082867284728764a672837271627642876183213240814021408420))).map Grid.toRows)
private def box29424_11_gram39_run0 : Option (Grid 12) := box29424_11_gram39_run0Rows.map Grid.ofRows
private theorem box29424_11_gram39_run0_eq : (box29424_11_gram38_left.bind (run row29424Orientation.signs 17 0x6174217471407082867284728764a672837271627642876183213240814021408420)) = box29424_11_gram39_run0 := by decide +kernel

private theorem box29424_11_gram39_run : box29424_11_gram38_left.bind (run row29424Orientation.signs 17 0x6174217471407082867284728764a672837271627642876183213240814021408420) = box29424_11_gram39_run0 :=
  box29424_11_gram39_run0_eq

private def box29424_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram39_run0 0 0 0 8 (177896515519559) false).map Grid.toRows)
private def box29424_11_gram39_left : Option (Grid 12) := box29424_11_gram39_leftRows.map Grid.ofRows
private theorem box29424_11_gram39_left_eq : splitChild? row29424Orientation.signs box29424_11_gram39_run0 0 0 0 8 (177896515519559) false = box29424_11_gram39_left := by decide +kernel

private def box29424_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram39_run0 0 0 0 8 (177896515519559) true).map Grid.toRows)
private def box29424_11_gram39_right : Option (Grid 12) := box29424_11_gram39_rightRows.map Grid.ofRows
private theorem box29424_11_gram39_right_eq : splitChild? row29424Orientation.signs box29424_11_gram39_run0 0 0 0 8 (177896515519559) true = box29424_11_gram39_right := by decide +kernel

private def box29424_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram39_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba846174b8919681a470a198b496a1b5b165ba84a0847162913265b1b891968192819421a970a470a098b496b196617421749043a9829782a072973291329032968194819281a471b861942173407140a287b196a186b165a68497827082874291329681658192813280834081408420))).map Grid.toRows)
private def box29424_11_gram40_run0 : Option (Grid 12) := box29424_11_gram40_run0Rows.map Grid.ofRows
private theorem box29424_11_gram40_run0_eq : (box29424_11_gram39_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba846174b8919681a470a198b496a1b5b165ba84a0847162913265b1b891968192819421a970a470a098b496b196617421749043a9829782a072973291329032968194819281a471b861942173407140a287b196a186b165a68497827082874291329681658192813280834081408420)) = box29424_11_gram40_run0 := by decide +kernel

private def box29424_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram40_run0.bind (run row29424Orientation.signs 26 0x91b6b1a5ba846174b8919681a470a198b496a1b5b165ba84a0847162913265b1b891968192819421a970a470a098b496b1966174))).map Grid.toRows)
private def box29424_11_gram40_run32 : Option (Grid 12) := box29424_11_gram40_run32Rows.map Grid.ofRows
private theorem box29424_11_gram40_run32_eq : (box29424_11_gram40_run0.bind (run row29424Orientation.signs 26 0x91b6b1a5ba846174b8919681a470a198b496a1b5b165ba84a0847162913265b1b891968192819421a970a470a098b496b1966174)) = box29424_11_gram40_run32 := by decide +kernel

private theorem box29424_11_gram40_run : box29424_11_gram39_left.bind (run row29424Orientation.signs 58 0x91b6b1a5ba846174b8919681a470a198b496a1b5b165ba84a0847162913265b1b891968192819421a970a470a098b496b196617421749043a9829782a072973291329032968194819281a471b861942173407140a287b196a186b165a68497827082874291329681658192813280834081408420) = box29424_11_gram40_run32 :=
  run_from_eq row29424Orientation.signs 32 26 0x91b6b1a5ba846174b8919681a470a198b496a1b5b165ba84a0847162913265b1b891968192819421a970a470a098b496b196617421749043a9829782a072973291329032968194819281a471b861942173407140a287b196a186b165a68497827082874291329681658192813280834081408420 box29424_11_gram40_run0_eq (box29424_11_gram40_run32_eq)

def box29424_11_gram40 : Tree 12 := .close 58 0x91b6b1a5ba846174b8919681a470a198b496a1b5b165ba84a0847162913265b1b891968192819421a970a470a098b496b196617421749043a9829782a072973291329032968194819281a471b861942173407140a287b196a186b165a68497827082874291329681658192813280834081408420
private theorem box29424_11_gram40_checked : box29424_11_gram40.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box29424_11_gram40_run (by decide +kernel)

private def box29424_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram39_right.bind (run row29424Orientation.signs 13 0x607291329281a287978287429132928132808340814084208320))).map Grid.toRows)
private def box29424_11_gram41_run0 : Option (Grid 12) := box29424_11_gram41_run0Rows.map Grid.ofRows
private theorem box29424_11_gram41_run0_eq : (box29424_11_gram39_right.bind (run row29424Orientation.signs 13 0x607291329281a287978287429132928132808340814084208320)) = box29424_11_gram41_run0 := by decide +kernel

private theorem box29424_11_gram41_run : box29424_11_gram39_right.bind (run row29424Orientation.signs 13 0x607291329281a287978287429132928132808340814084208320) = box29424_11_gram41_run0 :=
  box29424_11_gram41_run0_eq

private def box29424_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram41_run0 0 0 2 4 (-128043682691774) false).map Grid.toRows)
private def box29424_11_gram41_left : Option (Grid 12) := box29424_11_gram41_leftRows.map Grid.ofRows
private theorem box29424_11_gram41_left_eq : splitChild? row29424Orientation.signs box29424_11_gram41_run0 0 0 2 4 (-128043682691774) false = box29424_11_gram41_left := by decide +kernel

private def box29424_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram41_run0 0 0 2 4 (-128043682691774) true).map Grid.toRows)
private def box29424_11_gram41_right : Option (Grid 12) := box29424_11_gram41_rightRows.map Grid.ofRows
private theorem box29424_11_gram41_right_eq : splitChild? row29424Orientation.signs box29424_11_gram41_run0 0 0 2 4 (-128043682691774) true = box29424_11_gram41_right := by decide +kernel

private def box29424_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram41_left.bind (run row29424Orientation.signs 32 0xb196b1a5ba73ba63b763b392a392a192a982a382913296819281b261834073406340a687a287b396b196a186b165a684617421748764a672867284726072b762764270426042913296816581928163218740324081408420))).map Grid.toRows)
private def box29424_11_gram42_run0 : Option (Grid 12) := box29424_11_gram42_run0Rows.map Grid.ofRows
private theorem box29424_11_gram42_run0_eq : (box29424_11_gram41_left.bind (run row29424Orientation.signs 32 0xb196b1a5ba73ba63b763b392a392a192a982a382913296819281b261834073406340a687a287b396b196a186b165a684617421748764a672867284726072b762764270426042913296816581928163218740324081408420)) = box29424_11_gram42_run0 := by decide +kernel

private def box29424_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram42_run0.bind (run row29424Orientation.signs 12 0xb196b1a5ba73ba63b763b392a392a192a982a38291329681))).map Grid.toRows)
private def box29424_11_gram42_run32 : Option (Grid 12) := box29424_11_gram42_run32Rows.map Grid.ofRows
private theorem box29424_11_gram42_run32_eq : (box29424_11_gram42_run0.bind (run row29424Orientation.signs 12 0xb196b1a5ba73ba63b763b392a392a192a982a38291329681)) = box29424_11_gram42_run32 := by decide +kernel

private theorem box29424_11_gram42_run : box29424_11_gram41_left.bind (run row29424Orientation.signs 44 0xb196b1a5ba73ba63b763b392a392a192a982a382913296819281b261834073406340a687a287b396b196a186b165a684617421748764a672867284726072b762764270426042913296816581928163218740324081408420) = box29424_11_gram42_run32 :=
  run_from_eq row29424Orientation.signs 32 12 0xb196b1a5ba73ba63b763b392a392a192a982a382913296819281b261834073406340a687a287b396b196a186b165a684617421748764a672867284726072b762764270426042913296816581928163218740324081408420 box29424_11_gram42_run0_eq (box29424_11_gram42_run32_eq)

def box29424_11_gram42 : Tree 12 := .close 44 0xb196b1a5ba73ba63b763b392a392a192a982a382913296819281b261834073406340a687a287b396b196a186b165a684617421748764a672867284726072b762764270426042913296816581928163218740324081408420
private theorem box29424_11_gram42_checked : box29424_11_gram42.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box29424_11_gram42_run (by decide +kernel)

private def box29424_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram41_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b7639672b7629681a671b261a34097a8a398a198b396b196a386a186a08491329681928196216321a970a670a47073406340a098a086b16561742174904397829082a0727162706260429732913294819281a671a47132808340734081407140a287a186a684658461742174a6728672847260727062874276426042))).map Grid.toRows)
private def box29424_11_gram43_run0 : Option (Grid 12) := box29424_11_gram43_run0Rows.map Grid.ofRows
private theorem box29424_11_gram43_run0_eq : (box29424_11_gram41_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b7639672b7629681a671b261a34097a8a398a198b396b196a386a186a08491329681928196216321a970a670a47073406340a098a086b16561742174904397829082a0727162706260429732913294819281a671a47132808340734081407140a287a186a684658461742174a6728672847260727062874276426042)) = box29424_11_gram43_run0 := by decide +kernel

private def box29424_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram43_run0.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b7639672b7629681a671b261a34097a8a398a198b396b196a386a186a08491329681928196216321a970a670a47073406340a098a086b16561742174))).map Grid.toRows)
private def box29424_11_gram43_run32 : Option (Grid 12) := box29424_11_gram43_run32Rows.map Grid.ofRows
private theorem box29424_11_gram43_run32_eq : (box29424_11_gram43_run0.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b7639672b7629681a671b261a34097a8a398a198b396b196a386a186a08491329681928196216321a970a670a47073406340a098a086b16561742174)) = box29424_11_gram43_run32 := by decide +kernel

private def box29424_11_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram43_run32.bind (run row29424Orientation.signs 2 0x91b6b1a5))).map Grid.toRows)
private def box29424_11_gram43_run64 : Option (Grid 12) := box29424_11_gram43_run64Rows.map Grid.ofRows
private theorem box29424_11_gram43_run64_eq : (box29424_11_gram43_run32.bind (run row29424Orientation.signs 2 0x91b6b1a5)) = box29424_11_gram43_run64 := by decide +kernel

private theorem box29424_11_gram43_run : box29424_11_gram41_right.bind (run row29424Orientation.signs 66 0x91b6b1a5ba73ba63b7639672b7629681a671b261a34097a8a398a198b396b196a386a186a08491329681928196216321a970a670a47073406340a098a086b16561742174904397829082a0727162706260429732913294819281a671a47132808340734081407140a287a186a684658461742174a6728672847260727062874276426042) = box29424_11_gram43_run64 :=
  run_from_eq row29424Orientation.signs 32 34 0x91b6b1a5ba73ba63b7639672b7629681a671b261a34097a8a398a198b396b196a386a186a08491329681928196216321a970a670a47073406340a098a086b16561742174904397829082a0727162706260429732913294819281a671a47132808340734081407140a287a186a684658461742174a6728672847260727062874276426042 box29424_11_gram43_run0_eq (run_from_eq row29424Orientation.signs 32 2 0x91b6b1a5ba73ba63b7639672b7629681a671b261a34097a8a398a198b396b196a386a186a08491329681928196216321a970a670a47073406340a098a086b16561742174 box29424_11_gram43_run32_eq (box29424_11_gram43_run64_eq))

def box29424_11_gram43 : Tree 12 := .close 66 0x91b6b1a5ba73ba63b7639672b7629681a671b261a34097a8a398a198b396b196a386a186a08491329681928196216321a970a670a47073406340a098a086b16561742174904397829082a0727162706260429732913294819281a671a47132808340734081407140a287a186a684658461742174a6728672847260727062874276426042
private theorem box29424_11_gram43_checked : box29424_11_gram43.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box29424_11_gram43_run (by decide +kernel)

def box29424_11_gram41 : Tree 12 := .split 13 0x607291329281a287978287429132928132808340814084208320 2 4 (-128043682691774) box29424_11_gram42 box29424_11_gram43
private theorem box29424_11_gram41_checked : box29424_11_gram41.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box29424_11_gram41_run box29424_11_gram41_left_eq box29424_11_gram41_right_eq box29424_11_gram42_checked box29424_11_gram43_checked

def box29424_11_gram39 : Tree 12 := .split 17 0x6174217471407082867284728764a672837271627642876183213240814021408420 0 8 (177896515519559) box29424_11_gram40 box29424_11_gram41
private theorem box29424_11_gram39_checked : box29424_11_gram39.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box29424_11_gram39_run box29424_11_gram39_left_eq box29424_11_gram39_right_eq box29424_11_gram40_checked box29424_11_gram41_checked

private def box29424_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram38_right.bind (run row29424Orientation.signs 32 0xa970a098b39696219521a9709043a082a672b76297329281b2619421a098a284904391329281942163213240976491329681928152815261324196218621942173402140617421747062604271408130607476427042834181408420))).map Grid.toRows)
private def box29424_11_gram44_run0 : Option (Grid 12) := box29424_11_gram44_run0Rows.map Grid.ofRows
private theorem box29424_11_gram44_run0_eq : (box29424_11_gram38_right.bind (run row29424Orientation.signs 32 0xa970a098b39696219521a9709043a082a672b76297329281b2619421a098a284904391329281942163213240976491329681928152815261324196218621942173402140617421747062604271408130607476427042834181408420)) = box29424_11_gram44_run0 := by decide +kernel

private def box29424_11_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram44_run0.bind (run row29424Orientation.signs 14 0xa970a098b39696219521a9709043a082a672b76297329281b2619421))).map Grid.toRows)
private def box29424_11_gram44_run32 : Option (Grid 12) := box29424_11_gram44_run32Rows.map Grid.ofRows
private theorem box29424_11_gram44_run32_eq : (box29424_11_gram44_run0.bind (run row29424Orientation.signs 14 0xa970a098b39696219521a9709043a082a672b76297329281b2619421)) = box29424_11_gram44_run32 := by decide +kernel

private theorem box29424_11_gram44_run : box29424_11_gram38_right.bind (run row29424Orientation.signs 46 0xa970a098b39696219521a9709043a082a672b76297329281b2619421a098a284904391329281942163213240976491329681928152815261324196218621942173402140617421747062604271408130607476427042834181408420) = box29424_11_gram44_run32 :=
  run_from_eq row29424Orientation.signs 32 14 0xa970a098b39696219521a9709043a082a672b76297329281b2619421a098a284904391329281942163213240976491329681928152815261324196218621942173402140617421747062604271408130607476427042834181408420 box29424_11_gram44_run0_eq (box29424_11_gram44_run32_eq)

private def box29424_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram44_run32 0 0 0 8 (177896515519559) false).map Grid.toRows)
private def box29424_11_gram44_left : Option (Grid 12) := box29424_11_gram44_leftRows.map Grid.ofRows
private theorem box29424_11_gram44_left_eq : splitChild? row29424Orientation.signs box29424_11_gram44_run32 0 0 0 8 (177896515519559) false = box29424_11_gram44_left := by decide +kernel

private def box29424_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram44_run32 0 0 0 8 (177896515519559) true).map Grid.toRows)
private def box29424_11_gram44_right : Option (Grid 12) := box29424_11_gram44_rightRows.map Grid.ofRows
private theorem box29424_11_gram44_right_eq : splitChild? row29424Orientation.signs box29424_11_gram44_run32 0 0 0 8 (177896515519559) true = box29424_11_gram44_right := by decide +kernel

private def box29424_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram44_left.bind (run row29424Orientation.signs 32 0x61b991b6b1a5ba73b763b392b291b261a370a186a086b1a5ba73ba63b763b392b261a651a670a398a186a086b165a651a970a670a37065b9a398a198a098b1969043962195219421a97091329281526165b9a09896219521904390829672973291325261862194216321602165b9617492819621952173407140708291329281528187408140813084208320))).map Grid.toRows)
private def box29424_11_gram45_run0 : Option (Grid 12) := box29424_11_gram45_run0Rows.map Grid.ofRows
private theorem box29424_11_gram45_run0_eq : (box29424_11_gram44_left.bind (run row29424Orientation.signs 32 0x61b991b6b1a5ba73b763b392b291b261a370a186a086b1a5ba73ba63b763b392b261a651a670a398a186a086b165a651a970a670a37065b9a398a198a098b1969043962195219421a97091329281526165b9a09896219521904390829672973291325261862194216321602165b9617492819621952173407140708291329281528187408140813084208320)) = box29424_11_gram45_run0 := by decide +kernel

private def box29424_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram45_run0.bind (run row29424Orientation.signs 32 0x61b991b6b1a5ba73b763b392b291b261a370a186a086b1a5ba73ba63b763b392b261a651a670a398a186a086b165a651a970a670a37065b9a398a198a098b1969043962195219421a9709132))).map Grid.toRows)
private def box29424_11_gram45_run32 : Option (Grid 12) := box29424_11_gram45_run32Rows.map Grid.ofRows
private theorem box29424_11_gram45_run32_eq : (box29424_11_gram45_run0.bind (run row29424Orientation.signs 32 0x61b991b6b1a5ba73b763b392b291b261a370a186a086b1a5ba73ba63b763b392b261a651a670a398a186a086b165a651a970a670a37065b9a398a198a098b1969043962195219421a9709132)) = box29424_11_gram45_run32 := by decide +kernel

private def box29424_11_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram45_run32.bind (run row29424Orientation.signs 6 0x61b991b6b1a5ba73b763b392))).map Grid.toRows)
private def box29424_11_gram45_run64 : Option (Grid 12) := box29424_11_gram45_run64Rows.map Grid.ofRows
private theorem box29424_11_gram45_run64_eq : (box29424_11_gram45_run32.bind (run row29424Orientation.signs 6 0x61b991b6b1a5ba73b763b392)) = box29424_11_gram45_run64 := by decide +kernel

private theorem box29424_11_gram45_run : box29424_11_gram44_left.bind (run row29424Orientation.signs 70 0x61b991b6b1a5ba73b763b392b291b261a370a186a086b1a5ba73ba63b763b392b261a651a670a398a186a086b165a651a970a670a37065b9a398a198a098b1969043962195219421a97091329281526165b9a09896219521904390829672973291325261862194216321602165b9617492819621952173407140708291329281528187408140813084208320) = box29424_11_gram45_run64 :=
  run_from_eq row29424Orientation.signs 32 38 0x61b991b6b1a5ba73b763b392b291b261a370a186a086b1a5ba73ba63b763b392b261a651a670a398a186a086b165a651a970a670a37065b9a398a198a098b1969043962195219421a97091329281526165b9a09896219521904390829672973291325261862194216321602165b9617492819621952173407140708291329281528187408140813084208320 box29424_11_gram45_run0_eq (run_from_eq row29424Orientation.signs 32 6 0x61b991b6b1a5ba73b763b392b291b261a370a186a086b1a5ba73ba63b763b392b261a651a670a398a186a086b165a651a970a670a37065b9a398a198a098b1969043962195219421a9709132 box29424_11_gram45_run32_eq (box29424_11_gram45_run64_eq))

def box29424_11_gram45 : Tree 12 := .close 70 0x61b991b6b1a5ba73b763b392b291b261a370a186a086b1a5ba73ba63b763b392b261a651a670a398a186a086b165a651a970a670a37065b9a398a198a098b1969043962195219421a97091329281526165b9a09896219521904390829672973291325261862194216321602165b9617492819621952173407140708291329281528187408140813084208320
private theorem box29424_11_gram45_checked : box29424_11_gram45.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box29424_11_gram45_run (by decide +kernel)

private def box29424_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram44_right.bind (run row29424Orientation.signs 32 0xb1a5ba73b392b192b762b291b261a198b1a5ba73ba63b763b3929281b261a970a670a370a398a198a098b165a97065b9a098b196908296729732913290329681928186218140813084208320))).map Grid.toRows)
private def box29424_11_gram46_run0 : Option (Grid 12) := box29424_11_gram46_run0Rows.map Grid.ofRows
private theorem box29424_11_gram46_run0_eq : (box29424_11_gram44_right.bind (run row29424Orientation.signs 32 0xb1a5ba73b392b192b762b291b261a198b1a5ba73ba63b763b3929281b261a970a670a370a398a198a098b165a97065b9a098b196908296729732913290329681928186218140813084208320)) = box29424_11_gram46_run0 := by decide +kernel

private def box29424_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram46_run0.bind (run row29424Orientation.signs 6 0xb1a5ba73b392b192b762b291))).map Grid.toRows)
private def box29424_11_gram46_run32 : Option (Grid 12) := box29424_11_gram46_run32Rows.map Grid.ofRows
private theorem box29424_11_gram46_run32_eq : (box29424_11_gram46_run0.bind (run row29424Orientation.signs 6 0xb1a5ba73b392b192b762b291)) = box29424_11_gram46_run32 := by decide +kernel

private theorem box29424_11_gram46_run : box29424_11_gram44_right.bind (run row29424Orientation.signs 38 0xb1a5ba73b392b192b762b291b261a198b1a5ba73ba63b763b3929281b261a970a670a370a398a198a098b165a97065b9a098b196908296729732913290329681928186218140813084208320) = box29424_11_gram46_run32 :=
  run_from_eq row29424Orientation.signs 32 6 0xb1a5ba73b392b192b762b291b261a198b1a5ba73ba63b763b3929281b261a970a670a370a398a198a098b165a97065b9a098b196908296729732913290329681928186218140813084208320 box29424_11_gram46_run0_eq (box29424_11_gram46_run32_eq)

def box29424_11_gram46 : Tree 12 := .close 38 0xb1a5ba73b392b192b762b291b261a198b1a5ba73ba63b763b3929281b261a970a670a370a398a198a098b165a97065b9a098b196908296729732913290329681928186218140813084208320
private theorem box29424_11_gram46_checked : box29424_11_gram46.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box29424_11_gram46_run (by decide +kernel)

def box29424_11_gram44 : Tree 12 := .split 46 0xa970a098b39696219521a9709043a082a672b76297329281b2619421a098a284904391329281942163213240976491329681928152815261324196218621942173402140617421747062604271408130607476427042834181408420 0 8 (177896515519559) box29424_11_gram45 box29424_11_gram46
private theorem box29424_11_gram44_checked : box29424_11_gram44.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box29424_11_gram44_run box29424_11_gram44_left_eq box29424_11_gram44_right_eq box29424_11_gram45_checked box29424_11_gram46_checked

def box29424_11_gram38 : Tree 12 := .split 3 0x847287608130 2 4 (-119588017216803) box29424_11_gram39 box29424_11_gram44
theorem box29424_11_gram38_checked : box29424_11_gram38.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box29424_11_gram38_run box29424_11_gram38_left_eq box29424_11_gram38_right_eq box29424_11_gram39_checked box29424_11_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
