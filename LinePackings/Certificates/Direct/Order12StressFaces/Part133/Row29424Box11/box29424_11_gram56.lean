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
private def box29424_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram14_right.bind (run row29424Orientation.signs 1 0x8462))).map Grid.toRows)
private def box29424_11_gram56_run0 : Option (Grid 12) := box29424_11_gram56_run0Rows.map Grid.ofRows
private theorem box29424_11_gram56_run0_eq : (box29424_11_gram14_right.bind (run row29424Orientation.signs 1 0x8462)) = box29424_11_gram56_run0 := by decide +kernel

private theorem box29424_11_gram56_run : box29424_11_gram14_right.bind (run row29424Orientation.signs 1 0x8462) = box29424_11_gram56_run0 :=
  box29424_11_gram56_run0_eq

private def box29424_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram56_run0 0 0 0 8 (167788316018843) false).map Grid.toRows)
private def box29424_11_gram56_left : Option (Grid 12) := box29424_11_gram56_leftRows.map Grid.ofRows
private theorem box29424_11_gram56_left_eq : splitChild? row29424Orientation.signs box29424_11_gram56_run0 0 0 0 8 (167788316018843) false = box29424_11_gram56_left := by decide +kernel

private def box29424_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram56_run0 0 0 0 8 (167788316018843) true).map Grid.toRows)
private def box29424_11_gram56_right : Option (Grid 12) := box29424_11_gram56_rightRows.map Grid.ofRows
private theorem box29424_11_gram56_right_eq : splitChild? row29424Orientation.signs box29424_11_gram56_run0 0 0 0 8 (167788316018843) true = box29424_11_gram56_right := by decide +kernel

private def box29424_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram56_left.bind (run row29424Orientation.signs 3 0x814081308420))).map Grid.toRows)
private def box29424_11_gram57_run0 : Option (Grid 12) := box29424_11_gram57_run0Rows.map Grid.ofRows
private theorem box29424_11_gram57_run0_eq : (box29424_11_gram56_left.bind (run row29424Orientation.signs 3 0x814081308420)) = box29424_11_gram57_run0 := by decide +kernel

private theorem box29424_11_gram57_run : box29424_11_gram56_left.bind (run row29424Orientation.signs 3 0x814081308420) = box29424_11_gram57_run0 :=
  box29424_11_gram57_run0_eq

private def box29424_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram57_run0 0 0 2 4 (-64086328335980) false).map Grid.toRows)
private def box29424_11_gram57_left : Option (Grid 12) := box29424_11_gram57_leftRows.map Grid.ofRows
private theorem box29424_11_gram57_left_eq : splitChild? row29424Orientation.signs box29424_11_gram57_run0 0 0 2 4 (-64086328335980) false = box29424_11_gram57_left := by decide +kernel

private def box29424_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram57_run0 0 0 2 4 (-64086328335980) true).map Grid.toRows)
private def box29424_11_gram57_right : Option (Grid 12) := box29424_11_gram57_rightRows.map Grid.ofRows
private theorem box29424_11_gram57_right_eq : splitChild? row29424Orientation.signs box29424_11_gram57_run0 0 0 2 4 (-64086328335980) true = box29424_11_gram57_right := by decide +kernel

private def box29424_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram57_left.bind (run row29424Orientation.signs 2 0x83418420))).map Grid.toRows)
private def box29424_11_gram58_run0 : Option (Grid 12) := box29424_11_gram58_run0Rows.map Grid.ofRows
private theorem box29424_11_gram58_run0_eq : (box29424_11_gram57_left.bind (run row29424Orientation.signs 2 0x83418420)) = box29424_11_gram58_run0 := by decide +kernel

private theorem box29424_11_gram58_run : box29424_11_gram57_left.bind (run row29424Orientation.signs 2 0x83418420) = box29424_11_gram58_run0 :=
  box29424_11_gram58_run0_eq

private def box29424_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram58_run0 0 0 0 8 (147571917017411) false).map Grid.toRows)
private def box29424_11_gram58_left : Option (Grid 12) := box29424_11_gram58_leftRows.map Grid.ofRows
private theorem box29424_11_gram58_left_eq : splitChild? row29424Orientation.signs box29424_11_gram58_run0 0 0 0 8 (147571917017411) false = box29424_11_gram58_left := by decide +kernel

private def box29424_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram58_run0 0 0 0 8 (147571917017411) true).map Grid.toRows)
private def box29424_11_gram58_right : Option (Grid 12) := box29424_11_gram58_rightRows.map Grid.ofRows
private theorem box29424_11_gram58_right_eq : splitChild? row29424Orientation.signs box29424_11_gram58_run0 0 0 0 8 (147571917017411) true = box29424_11_gram58_right := by decide +kernel

private def box29424_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram58_left.bind (run row29424Orientation.signs 32 0xa186a1b5ba73a673b763b1637642a371a651862163217340714042302130321065b9a398b397a1866174b763a67270627642604297329281a9719621862195216321a6707340714042302130832081203210a098b397a287a186a2846174b763a082a67270627642604297328732913292815261b32163216021974073407140423021303210a28461749782b76270627642714260428732913290329281b261523194216021874084304230213083208120321032402140213094803280834081408420))).map Grid.toRows)
private def box29424_11_gram59_run0 : Option (Grid 12) := box29424_11_gram59_run0Rows.map Grid.ofRows
private theorem box29424_11_gram59_run0_eq : (box29424_11_gram58_left.bind (run row29424Orientation.signs 32 0xa186a1b5ba73a673b763b1637642a371a651862163217340714042302130321065b9a398b397a1866174b763a67270627642604297329281a9719621862195216321a6707340714042302130832081203210a098b397a287a186a2846174b763a082a67270627642604297328732913292815261b32163216021974073407140423021303210a28461749782b76270627642714260428732913290329281b261523194216021874084304230213083208120321032402140213094803280834081408420)) = box29424_11_gram59_run0 := by decide +kernel

private def box29424_11_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram59_run0.bind (run row29424Orientation.signs 32 0xa186a1b5ba73a673b763b1637642a371a651862163217340714042302130321065b9a398b397a1866174b763a67270627642604297329281a9719621862195216321a6707340714042302130832081203210a098b397a287a186a2846174b763a082a67270627642604297328732913292815261b3216321602197407340714042302130))).map Grid.toRows)
private def box29424_11_gram59_run32 : Option (Grid 12) := box29424_11_gram59_run32Rows.map Grid.ofRows
private theorem box29424_11_gram59_run32_eq : (box29424_11_gram59_run0.bind (run row29424Orientation.signs 32 0xa186a1b5ba73a673b763b1637642a371a651862163217340714042302130321065b9a398b397a1866174b763a67270627642604297329281a9719621862195216321a6707340714042302130832081203210a098b397a287a186a2846174b763a082a67270627642604297328732913292815261b3216321602197407340714042302130)) = box29424_11_gram59_run32 := by decide +kernel

private def box29424_11_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram59_run32.bind (run row29424Orientation.signs 32 0xa186a1b5ba73a673b763b1637642a371a651862163217340714042302130321065b9a398b397a1866174b763a67270627642604297329281a9719621862195216321a670))).map Grid.toRows)
private def box29424_11_gram59_run64 : Option (Grid 12) := box29424_11_gram59_run64Rows.map Grid.ofRows
private theorem box29424_11_gram59_run64_eq : (box29424_11_gram59_run32.bind (run row29424Orientation.signs 32 0xa186a1b5ba73a673b763b1637642a371a651862163217340714042302130321065b9a398b397a1866174b763a67270627642604297329281a9719621862195216321a670)) = box29424_11_gram59_run64 := by decide +kernel

private def box29424_11_gram59_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram59_run64.bind (run row29424Orientation.signs 2 0xa186a1b5))).map Grid.toRows)
private def box29424_11_gram59_run96 : Option (Grid 12) := box29424_11_gram59_run96Rows.map Grid.ofRows
private theorem box29424_11_gram59_run96_eq : (box29424_11_gram59_run64.bind (run row29424Orientation.signs 2 0xa186a1b5)) = box29424_11_gram59_run96 := by decide +kernel

private theorem box29424_11_gram59_run : box29424_11_gram58_left.bind (run row29424Orientation.signs 98 0xa186a1b5ba73a673b763b1637642a371a651862163217340714042302130321065b9a398b397a1866174b763a67270627642604297329281a9719621862195216321a6707340714042302130832081203210a098b397a287a186a2846174b763a082a67270627642604297328732913292815261b32163216021974073407140423021303210a28461749782b76270627642714260428732913290329281b261523194216021874084304230213083208120321032402140213094803280834081408420) = box29424_11_gram59_run96 :=
  run_from_eq row29424Orientation.signs 32 66 0xa186a1b5ba73a673b763b1637642a371a651862163217340714042302130321065b9a398b397a1866174b763a67270627642604297329281a9719621862195216321a6707340714042302130832081203210a098b397a287a186a2846174b763a082a67270627642604297328732913292815261b32163216021974073407140423021303210a28461749782b76270627642714260428732913290329281b261523194216021874084304230213083208120321032402140213094803280834081408420 box29424_11_gram59_run0_eq (run_from_eq row29424Orientation.signs 32 34 0xa186a1b5ba73a673b763b1637642a371a651862163217340714042302130321065b9a398b397a1866174b763a67270627642604297329281a9719621862195216321a6707340714042302130832081203210a098b397a287a186a2846174b763a082a67270627642604297328732913292815261b3216321602197407340714042302130 box29424_11_gram59_run32_eq (run_from_eq row29424Orientation.signs 32 2 0xa186a1b5ba73a673b763b1637642a371a651862163217340714042302130321065b9a398b397a1866174b763a67270627642604297329281a9719621862195216321a670 box29424_11_gram59_run64_eq (box29424_11_gram59_run96_eq)))

def box29424_11_gram59 : Tree 12 := .close 98 0xa186a1b5ba73a673b763b1637642a371a651862163217340714042302130321065b9a398b397a1866174b763a67270627642604297329281a9719621862195216321a6707340714042302130832081203210a098b397a287a186a2846174b763a082a67270627642604297328732913292815261b32163216021974073407140423021303210a28461749782b76270627642714260428732913290329281b261523194216021874084304230213083208120321032402140213094803280834081408420
private theorem box29424_11_gram59_checked : box29424_11_gram59.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram58_left = true :=
  Tree.checkToFrom_close_eq box29424_11_gram59_run (by decide +kernel)

private def box29424_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram58_right.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b76376429132928196216321a37073407140423021303210a398a198a098b3976174b763706276426042973291329032928163216021a970734071404230213081203210a0986174a0827082b7628742764297328732913290329281b32197407340714042302130832081203210a28470829780874032402140213090437082b2619480328087408340843083419041948081408420))).map Grid.toRows)
private def box29424_11_gram60_run0 : Option (Grid 12) := box29424_11_gram60_run0Rows.map Grid.ofRows
private theorem box29424_11_gram60_run0_eq : (box29424_11_gram58_right.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b76376429132928196216321a37073407140423021303210a398a198a098b3976174b763706276426042973291329032928163216021a970734071404230213081203210a0986174a0827082b7628742764297328732913290329281b32197407340714042302130832081203210a28470829780874032402140213090437082b2619480328087408340843083419041948081408420)) = box29424_11_gram60_run0 := by decide +kernel

private def box29424_11_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram60_run0.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b76376429132928196216321a37073407140423021303210a398a198a098b3976174b763706276426042973291329032928163216021a970734071404230213081203210a0986174a0827082b7628742764297328732))).map Grid.toRows)
private def box29424_11_gram60_run32 : Option (Grid 12) := box29424_11_gram60_run32Rows.map Grid.ofRows
private theorem box29424_11_gram60_run32_eq : (box29424_11_gram60_run0.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b76376429132928196216321a37073407140423021303210a398a198a098b3976174b763706276426042973291329032928163216021a970734071404230213081203210a0986174a0827082b7628742764297328732)) = box29424_11_gram60_run32 := by decide +kernel

private def box29424_11_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram60_run32.bind (run row29424Orientation.signs 15 0x91b6b1a56174ba73b76376429132928196216321a3707340714042302130))).map Grid.toRows)
private def box29424_11_gram60_run64 : Option (Grid 12) := box29424_11_gram60_run64Rows.map Grid.ofRows
private theorem box29424_11_gram60_run64_eq : (box29424_11_gram60_run32.bind (run row29424Orientation.signs 15 0x91b6b1a56174ba73b76376429132928196216321a3707340714042302130)) = box29424_11_gram60_run64 := by decide +kernel

private theorem box29424_11_gram60_run : box29424_11_gram58_right.bind (run row29424Orientation.signs 79 0x91b6b1a56174ba73b76376429132928196216321a37073407140423021303210a398a198a098b3976174b763706276426042973291329032928163216021a970734071404230213081203210a0986174a0827082b7628742764297328732913290329281b32197407340714042302130832081203210a28470829780874032402140213090437082b2619480328087408340843083419041948081408420) = box29424_11_gram60_run64 :=
  run_from_eq row29424Orientation.signs 32 47 0x91b6b1a56174ba73b76376429132928196216321a37073407140423021303210a398a198a098b3976174b763706276426042973291329032928163216021a970734071404230213081203210a0986174a0827082b7628742764297328732913290329281b32197407340714042302130832081203210a28470829780874032402140213090437082b2619480328087408340843083419041948081408420 box29424_11_gram60_run0_eq (run_from_eq row29424Orientation.signs 32 15 0x91b6b1a56174ba73b76376429132928196216321a37073407140423021303210a398a198a098b3976174b763706276426042973291329032928163216021a970734071404230213081203210a0986174a0827082b7628742764297328732 box29424_11_gram60_run32_eq (box29424_11_gram60_run64_eq))

def box29424_11_gram60 : Tree 12 := .close 79 0x91b6b1a56174ba73b76376429132928196216321a37073407140423021303210a398a198a098b3976174b763706276426042973291329032928163216021a970734071404230213081203210a0986174a0827082b7628742764297328732913290329281b32197407340714042302130832081203210a28470829780874032402140213090437082b2619480328087408340843083419041948081408420
private theorem box29424_11_gram60_checked : box29424_11_gram60.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram58_right = true :=
  Tree.checkToFrom_close_eq box29424_11_gram60_run (by decide +kernel)

def box29424_11_gram58 : Tree 12 := .split 2 0x83418420 0 8 (147571917017411) box29424_11_gram59 box29424_11_gram60
private theorem box29424_11_gram58_checked : box29424_11_gram58.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box29424_11_gram58_run box29424_11_gram58_left_eq box29424_11_gram58_right_eq box29424_11_gram59_checked box29424_11_gram60_checked

private def box29424_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram57_right.bind (run row29424Orientation.signs 1 0x7642))).map Grid.toRows)
private def box29424_11_gram61_run0 : Option (Grid 12) := box29424_11_gram61_run0Rows.map Grid.ofRows
private theorem box29424_11_gram61_run0_eq : (box29424_11_gram57_right.bind (run row29424Orientation.signs 1 0x7642)) = box29424_11_gram61_run0 := by decide +kernel

private theorem box29424_11_gram61_run : box29424_11_gram57_right.bind (run row29424Orientation.signs 1 0x7642) = box29424_11_gram61_run0 :=
  box29424_11_gram61_run0_eq

def box29424_11_gram61 : Tree 12 := .close 1 0x7642
private theorem box29424_11_gram61_checked : box29424_11_gram61.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box29424_11_gram61_run (by decide +kernel)

def box29424_11_gram57 : Tree 12 := .split 3 0x814081308420 2 4 (-64086328335980) box29424_11_gram58 box29424_11_gram61
private theorem box29424_11_gram57_checked : box29424_11_gram57.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box29424_11_gram57_run box29424_11_gram57_left_eq box29424_11_gram57_right_eq box29424_11_gram58_checked box29424_11_gram61_checked

private theorem box29424_11_gram62_run : box29424_11_gram56_right.bind (run row29424Orientation.signs 0 0x0) = box29424_11_gram56_right :=
  run_from_zero row29424Orientation.signs 0 box29424_11_gram56_right

private def box29424_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram56_right 0 0 2 4 (-64086328335980) false).map Grid.toRows)
private def box29424_11_gram62_left : Option (Grid 12) := box29424_11_gram62_leftRows.map Grid.ofRows
private theorem box29424_11_gram62_left_eq : splitChild? row29424Orientation.signs box29424_11_gram56_right 0 0 2 4 (-64086328335980) false = box29424_11_gram62_left := by decide +kernel

private def box29424_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram56_right 0 0 2 4 (-64086328335980) true).map Grid.toRows)
private def box29424_11_gram62_right : Option (Grid 12) := box29424_11_gram62_rightRows.map Grid.ofRows
private theorem box29424_11_gram62_right_eq : splitChild? row29424Orientation.signs box29424_11_gram56_right 0 0 2 4 (-64086328335980) true = box29424_11_gram62_right := by decide +kernel

private def box29424_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram62_left.bind (run row29424Orientation.signs 1 0x2174))).map Grid.toRows)
private def box29424_11_gram63_run0 : Option (Grid 12) := box29424_11_gram63_run0Rows.map Grid.ofRows
private theorem box29424_11_gram63_run0_eq : (box29424_11_gram62_left.bind (run row29424Orientation.signs 1 0x2174)) = box29424_11_gram63_run0 := by decide +kernel

private theorem box29424_11_gram63_run : box29424_11_gram62_left.bind (run row29424Orientation.signs 1 0x2174) = box29424_11_gram63_run0 :=
  box29424_11_gram63_run0_eq

private def box29424_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram63_run0 0 0 0 8 (188004715020275) false).map Grid.toRows)
private def box29424_11_gram63_left : Option (Grid 12) := box29424_11_gram63_leftRows.map Grid.ofRows
private theorem box29424_11_gram63_left_eq : splitChild? row29424Orientation.signs box29424_11_gram63_run0 0 0 0 8 (188004715020275) false = box29424_11_gram63_left := by decide +kernel

private def box29424_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram63_run0 0 0 0 8 (188004715020275) true).map Grid.toRows)
private def box29424_11_gram63_right : Option (Grid 12) := box29424_11_gram63_rightRows.map Grid.ofRows
private theorem box29424_11_gram63_right_eq : splitChild? row29424Orientation.signs box29424_11_gram63_run0 0 0 0 8 (188004715020275) true = box29424_11_gram63_right := by decide +kernel

private def box29424_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram63_left.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b76376429132962163217340423021303210a398a198b39661747082764287329132803296819281962186216321a9708740734081407140423081302130842083203210a0986174a082708276429732873291329032803292819740874073403240714021404230813032109043908270829781948192818741324187408340214084308130a28483412180814081308420))).map Grid.toRows)
private def box29424_11_gram64_run0 : Option (Grid 12) := box29424_11_gram64_run0Rows.map Grid.ofRows
private theorem box29424_11_gram64_run0_eq : (box29424_11_gram63_left.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b76376429132962163217340423021303210a398a198b39661747082764287329132803296819281962186216321a9708740734081407140423081302130842083203210a0986174a082708276429732873291329032803292819740874073403240714021404230813032109043908270829781948192818741324187408340214084308130a28483412180814081308420)) = box29424_11_gram64_run0 := by decide +kernel

private def box29424_11_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram64_run0.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b76376429132962163217340423021303210a398a198b39661747082764287329132803296819281962186216321a9708740734081407140423081302130842083203210a0986174a0827082764297328732))).map Grid.toRows)
private def box29424_11_gram64_run32 : Option (Grid 12) := box29424_11_gram64_run32Rows.map Grid.ofRows
private theorem box29424_11_gram64_run32_eq : (box29424_11_gram64_run0.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b76376429132962163217340423021303210a398a198b39661747082764287329132803296819281962186216321a9708740734081407140423081302130842083203210a0986174a0827082764297328732)) = box29424_11_gram64_run32 := by decide +kernel

private def box29424_11_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram64_run32.bind (run row29424Orientation.signs 13 0x91b6b1a56174ba73b76376429132962163217340423021303210))).map Grid.toRows)
private def box29424_11_gram64_run64 : Option (Grid 12) := box29424_11_gram64_run64Rows.map Grid.ofRows
private theorem box29424_11_gram64_run64_eq : (box29424_11_gram64_run32.bind (run row29424Orientation.signs 13 0x91b6b1a56174ba73b76376429132962163217340423021303210)) = box29424_11_gram64_run64 := by decide +kernel

private theorem box29424_11_gram64_run : box29424_11_gram63_left.bind (run row29424Orientation.signs 77 0x91b6b1a56174ba73b76376429132962163217340423021303210a398a198b39661747082764287329132803296819281962186216321a9708740734081407140423081302130842083203210a0986174a082708276429732873291329032803292819740874073403240714021404230813032109043908270829781948192818741324187408340214084308130a28483412180814081308420) = box29424_11_gram64_run64 :=
  run_from_eq row29424Orientation.signs 32 45 0x91b6b1a56174ba73b76376429132962163217340423021303210a398a198b39661747082764287329132803296819281962186216321a9708740734081407140423081302130842083203210a0986174a082708276429732873291329032803292819740874073403240714021404230813032109043908270829781948192818741324187408340214084308130a28483412180814081308420 box29424_11_gram64_run0_eq (run_from_eq row29424Orientation.signs 32 13 0x91b6b1a56174ba73b76376429132962163217340423021303210a398a198b39661747082764287329132803296819281962186216321a9708740734081407140423081302130842083203210a0986174a0827082764297328732 box29424_11_gram64_run32_eq (box29424_11_gram64_run64_eq))

def box29424_11_gram64 : Tree 12 := .close 77 0x91b6b1a56174ba73b76376429132962163217340423021303210a398a198b39661747082764287329132803296819281962186216321a9708740734081407140423081302130842083203210a0986174a082708276429732873291329032803292819740874073403240714021404230813032109043908270829781948192818741324187408340214084308130a28483412180814081308420
private theorem box29424_11_gram64_checked : box29424_11_gram64.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram63_left = true :=
  Tree.checkToFrom_close_eq box29424_11_gram64_run (by decide +kernel)

private def box29424_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram63_right.bind (run row29424Orientation.signs 2 0x81308320))).map Grid.toRows)
private def box29424_11_gram65_run0 : Option (Grid 12) := box29424_11_gram65_run0Rows.map Grid.ofRows
private theorem box29424_11_gram65_run0_eq : (box29424_11_gram63_right.bind (run row29424Orientation.signs 2 0x81308320)) = box29424_11_gram65_run0 := by decide +kernel

private theorem box29424_11_gram65_run : box29424_11_gram63_right.bind (run row29424Orientation.signs 2 0x81308320) = box29424_11_gram65_run0 :=
  box29424_11_gram65_run0_eq

private def box29424_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram65_run0 0 0 2 4 (-83381507301421) false).map Grid.toRows)
private def box29424_11_gram65_left : Option (Grid 12) := box29424_11_gram65_leftRows.map Grid.ofRows
private theorem box29424_11_gram65_left_eq : splitChild? row29424Orientation.signs box29424_11_gram65_run0 0 0 2 4 (-83381507301421) false = box29424_11_gram65_left := by decide +kernel

private def box29424_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram65_run0 0 0 2 4 (-83381507301421) true).map Grid.toRows)
private def box29424_11_gram65_right : Option (Grid 12) := box29424_11_gram65_rightRows.map Grid.ofRows
private theorem box29424_11_gram65_right_eq : splitChild? row29424Orientation.signs box29424_11_gram65_run0 0 0 2 4 (-83381507301421) true = box29424_11_gram65_right := by decide +kernel

private def box29424_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram65_left.bind (run row29424Orientation.signs 5 0x80438341843181408420))).map Grid.toRows)
private def box29424_11_gram66_run0 : Option (Grid 12) := box29424_11_gram66_run0Rows.map Grid.ofRows
private theorem box29424_11_gram66_run0_eq : (box29424_11_gram65_left.bind (run row29424Orientation.signs 5 0x80438341843181408420)) = box29424_11_gram66_run0 := by decide +kernel

private theorem box29424_11_gram66_run : box29424_11_gram65_left.bind (run row29424Orientation.signs 5 0x80438341843181408420) = box29424_11_gram66_run0 :=
  box29424_11_gram66_run0_eq

def box29424_11_gram66 : Tree 12 := .close 5 0x80438341843181408420
private theorem box29424_11_gram66_checked : box29424_11_gram66.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram65_left = true :=
  Tree.checkToFrom_close_eq box29424_11_gram66_run (by decide +kernel)

private def box29424_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram65_right.bind (run row29424Orientation.signs 4 0x3180834081408420))).map Grid.toRows)
private def box29424_11_gram67_run0 : Option (Grid 12) := box29424_11_gram67_run0Rows.map Grid.ofRows
private theorem box29424_11_gram67_run0_eq : (box29424_11_gram65_right.bind (run row29424Orientation.signs 4 0x3180834081408420)) = box29424_11_gram67_run0 := by decide +kernel

private theorem box29424_11_gram67_run : box29424_11_gram65_right.bind (run row29424Orientation.signs 4 0x3180834081408420) = box29424_11_gram67_run0 :=
  box29424_11_gram67_run0_eq

def box29424_11_gram67 : Tree 12 := .close 4 0x3180834081408420
private theorem box29424_11_gram67_checked : box29424_11_gram67.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram65_right = true :=
  Tree.checkToFrom_close_eq box29424_11_gram67_run (by decide +kernel)

def box29424_11_gram65 : Tree 12 := .split 2 0x81308320 2 4 (-83381507301421) box29424_11_gram66 box29424_11_gram67
private theorem box29424_11_gram65_checked : box29424_11_gram65.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram63_right = true :=
  Tree.checkToFrom_split_eq box29424_11_gram65_run box29424_11_gram65_left_eq box29424_11_gram65_right_eq box29424_11_gram66_checked box29424_11_gram67_checked

def box29424_11_gram63 : Tree 12 := .split 1 0x2174 0 8 (188004715020275) box29424_11_gram64 box29424_11_gram65
private theorem box29424_11_gram63_checked : box29424_11_gram63.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram62_left = true :=
  Tree.checkToFrom_split_eq box29424_11_gram63_run box29424_11_gram63_left_eq box29424_11_gram63_right_eq box29424_11_gram64_checked box29424_11_gram65_checked

private def box29424_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram62_right.bind (run row29424Orientation.signs 1 0x7642))).map Grid.toRows)
private def box29424_11_gram68_run0 : Option (Grid 12) := box29424_11_gram68_run0Rows.map Grid.ofRows
private theorem box29424_11_gram68_run0_eq : (box29424_11_gram62_right.bind (run row29424Orientation.signs 1 0x7642)) = box29424_11_gram68_run0 := by decide +kernel

private theorem box29424_11_gram68_run : box29424_11_gram62_right.bind (run row29424Orientation.signs 1 0x7642) = box29424_11_gram68_run0 :=
  box29424_11_gram68_run0_eq

def box29424_11_gram68 : Tree 12 := .close 1 0x7642
private theorem box29424_11_gram68_checked : box29424_11_gram68.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box29424_11_gram68_run (by decide +kernel)

def box29424_11_gram62 : Tree 12 := .split 0 0x0 2 4 (-64086328335980) box29424_11_gram63 box29424_11_gram68
private theorem box29424_11_gram62_checked : box29424_11_gram62.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram56_right = true :=
  Tree.checkToFrom_split_eq box29424_11_gram62_run box29424_11_gram62_left_eq box29424_11_gram62_right_eq box29424_11_gram63_checked box29424_11_gram68_checked

def box29424_11_gram56 : Tree 12 := .split 1 0x8462 0 8 (167788316018843) box29424_11_gram57 box29424_11_gram62
theorem box29424_11_gram56_checked : box29424_11_gram56.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box29424_11_gram56_run box29424_11_gram56_left_eq box29424_11_gram56_right_eq box29424_11_gram57_checked box29424_11_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
