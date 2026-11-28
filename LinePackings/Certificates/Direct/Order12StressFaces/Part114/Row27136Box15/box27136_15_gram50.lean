module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box15.Bounds

/-! # Gram checks for row 27136 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram49_left.bind (run row27136Orientation.signs 4 0x6497a1947194a974))).map Grid.toRows)
private def box27136_15_gram50_run0 : Option (Grid 12) := box27136_15_gram50_run0Rows.map Grid.ofRows
private theorem box27136_15_gram50_run0_eq : (box27136_15_gram49_left.bind (run row27136Orientation.signs 4 0x6497a1947194a974)) = box27136_15_gram50_run0 := by decide +kernel

private theorem box27136_15_gram50_run : box27136_15_gram49_left.bind (run row27136Orientation.signs 4 0x6497a1947194a974) = box27136_15_gram50_run0 :=
  box27136_15_gram50_run0_eq

private def box27136_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram50_run0 0 0 3 7 (143719492372233) false).map Grid.toRows)
private def box27136_15_gram50_left : Option (Grid 12) := box27136_15_gram50_leftRows.map Grid.ofRows
private theorem box27136_15_gram50_left_eq : splitChild? row27136Orientation.signs box27136_15_gram50_run0 0 0 3 7 (143719492372233) false = box27136_15_gram50_left := by decide +kernel

private def box27136_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram50_run0 0 0 3 7 (143719492372233) true).map Grid.toRows)
private def box27136_15_gram50_right : Option (Grid 12) := box27136_15_gram50_rightRows.map Grid.ofRows
private theorem box27136_15_gram50_right_eq : splitChild? row27136Orientation.signs box27136_15_gram50_run0 0 0 3 7 (143719492372233) true = box27136_15_gram50_right := by decide +kernel

private def box27136_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram50_left.bind (run row27136Orientation.signs 2 0x80438473))).map Grid.toRows)
private def box27136_15_gram51_run0 : Option (Grid 12) := box27136_15_gram51_run0Rows.map Grid.ofRows
private theorem box27136_15_gram51_run0_eq : (box27136_15_gram50_left.bind (run row27136Orientation.signs 2 0x80438473)) = box27136_15_gram51_run0 := by decide +kernel

private theorem box27136_15_gram51_run : box27136_15_gram50_left.bind (run row27136Orientation.signs 2 0x80438473) = box27136_15_gram51_run0 :=
  box27136_15_gram51_run0_eq

private def box27136_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram51_run0 0 0 4 7 (-69234501299619) false).map Grid.toRows)
private def box27136_15_gram51_left : Option (Grid 12) := box27136_15_gram51_leftRows.map Grid.ofRows
private theorem box27136_15_gram51_left_eq : splitChild? row27136Orientation.signs box27136_15_gram51_run0 0 0 4 7 (-69234501299619) false = box27136_15_gram51_left := by decide +kernel

private def box27136_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram51_run0 0 0 4 7 (-69234501299619) true).map Grid.toRows)
private def box27136_15_gram51_right : Option (Grid 12) := box27136_15_gram51_rightRows.map Grid.ofRows
private theorem box27136_15_gram51_right_eq : splitChild? row27136Orientation.signs box27136_15_gram51_run0 0 0 4 7 (-69234501299619) true = box27136_15_gram51_right := by decide +kernel

private def box27136_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram51_left.bind (run row27136Orientation.signs 15 0x90432180b1a563947194a0947094a9749374a17482738073714370433210))).map Grid.toRows)
private def box27136_15_gram52_run0 : Option (Grid 12) := box27136_15_gram52_run0Rows.map Grid.ofRows
private theorem box27136_15_gram52_run0_eq : (box27136_15_gram51_left.bind (run row27136Orientation.signs 15 0x90432180b1a563947194a0947094a9749374a17482738073714370433210)) = box27136_15_gram52_run0 := by decide +kernel

private theorem box27136_15_gram52_run : box27136_15_gram51_left.bind (run row27136Orientation.signs 15 0x90432180b1a563947194a0947094a9749374a17482738073714370433210) = box27136_15_gram52_run0 :=
  box27136_15_gram52_run0_eq

private def box27136_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram52_run0 0 0 3 7 (132722931492699) false).map Grid.toRows)
private def box27136_15_gram52_left : Option (Grid 12) := box27136_15_gram52_leftRows.map Grid.ofRows
private theorem box27136_15_gram52_left_eq : splitChild? row27136Orientation.signs box27136_15_gram52_run0 0 0 3 7 (132722931492699) false = box27136_15_gram52_left := by decide +kernel

private def box27136_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram52_run0 0 0 3 7 (132722931492699) true).map Grid.toRows)
private def box27136_15_gram52_right : Option (Grid 12) := box27136_15_gram52_rightRows.map Grid.ofRows
private theorem box27136_15_gram52_right_eq : splitChild? row27136Orientation.signs box27136_15_gram52_run0 0 0 3 7 (132722931492699) true = box27136_15_gram52_right := by decide +kernel

private def box27136_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram52_left.bind (run row27136Orientation.signs 3 0x927676929783))).map Grid.toRows)
private def box27136_15_gram53_run0 : Option (Grid 12) := box27136_15_gram53_run0Rows.map Grid.ofRows
private theorem box27136_15_gram53_run0_eq : (box27136_15_gram52_left.bind (run row27136Orientation.signs 3 0x927676929783)) = box27136_15_gram53_run0 := by decide +kernel

private theorem box27136_15_gram53_run : box27136_15_gram52_left.bind (run row27136Orientation.signs 3 0x927676929783) = box27136_15_gram53_run0 :=
  box27136_15_gram53_run0_eq

private def box27136_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram53_run0 0 0 4 7 (-75794189523955) false).map Grid.toRows)
private def box27136_15_gram53_left : Option (Grid 12) := box27136_15_gram53_leftRows.map Grid.ofRows
private theorem box27136_15_gram53_left_eq : splitChild? row27136Orientation.signs box27136_15_gram53_run0 0 0 4 7 (-75794189523955) false = box27136_15_gram53_left := by decide +kernel

private def box27136_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram53_run0 0 0 4 7 (-75794189523955) true).map Grid.toRows)
private def box27136_15_gram53_right : Option (Grid 12) := box27136_15_gram53_rightRows.map Grid.ofRows
private theorem box27136_15_gram53_right_eq : splitChild? row27136Orientation.signs box27136_15_gram53_run0 0 0 4 7 (-75794189523955) true = box27136_15_gram53_right := by decide +kernel

private def box27136_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram53_left.bind (run row27136Orientation.signs 32 0x918797a6a674a6b3ba5381438491ba51a340762063a960a9b198a6976497a974a174a07497837692b9826072927121909270974071947094a374937491749074847371437043))).map Grid.toRows)
private def box27136_15_gram54_run0 : Option (Grid 12) := box27136_15_gram54_run0Rows.map Grid.ofRows
private theorem box27136_15_gram54_run0_eq : (box27136_15_gram53_left.bind (run row27136Orientation.signs 32 0x918797a6a674a6b3ba5381438491ba51a340762063a960a9b198a6976497a974a174a07497837692b9826072927121909270974071947094a374937491749074847371437043)) = box27136_15_gram54_run0 := by decide +kernel

private def box27136_15_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram54_run0.bind (run row27136Orientation.signs 3 0x918797a6a674))).map Grid.toRows)
private def box27136_15_gram54_run32 : Option (Grid 12) := box27136_15_gram54_run32Rows.map Grid.ofRows
private theorem box27136_15_gram54_run32_eq : (box27136_15_gram54_run0.bind (run row27136Orientation.signs 3 0x918797a6a674)) = box27136_15_gram54_run32 := by decide +kernel

private theorem box27136_15_gram54_run : box27136_15_gram53_left.bind (run row27136Orientation.signs 35 0x918797a6a674a6b3ba5381438491ba51a340762063a960a9b198a6976497a974a174a07497837692b9826072927121909270974071947094a374937491749074847371437043) = box27136_15_gram54_run32 :=
  run_from_eq row27136Orientation.signs 32 3 0x918797a6a674a6b3ba5381438491ba51a340762063a960a9b198a6976497a974a174a07497837692b9826072927121909270974071947094a374937491749074847371437043 box27136_15_gram54_run0_eq (box27136_15_gram54_run32_eq)

def box27136_15_gram54 : Tree 12 := .close 35 0x918797a6a674a6b3ba5381438491ba51a340762063a960a9b198a6976497a974a174a07497837692b9826072927121909270974071947094a374937491749074847371437043
private theorem box27136_15_gram54_checked : box27136_15_gram54.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram54_run (by decide +kernel)

private def box27136_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram53_right.bind (run row27136Orientation.signs 14 0xb05176929271504121909276769254a192712190a1749174a0747143))).map Grid.toRows)
private def box27136_15_gram55_run0 : Option (Grid 12) := box27136_15_gram55_run0Rows.map Grid.ofRows
private theorem box27136_15_gram55_run0_eq : (box27136_15_gram53_right.bind (run row27136Orientation.signs 14 0xb05176929271504121909276769254a192712190a1749174a0747143)) = box27136_15_gram55_run0 := by decide +kernel

private theorem box27136_15_gram55_run : box27136_15_gram53_right.bind (run row27136Orientation.signs 14 0xb05176929271504121909276769254a192712190a1749174a0747143) = box27136_15_gram55_run0 :=
  box27136_15_gram55_run0_eq

private def box27136_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram55_run0 0 0 3 7 (127224651052932) false).map Grid.toRows)
private def box27136_15_gram55_left : Option (Grid 12) := box27136_15_gram55_leftRows.map Grid.ofRows
private theorem box27136_15_gram55_left_eq : splitChild? row27136Orientation.signs box27136_15_gram55_run0 0 0 3 7 (127224651052932) false = box27136_15_gram55_left := by decide +kernel

private def box27136_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram55_run0 0 0 3 7 (127224651052932) true).map Grid.toRows)
private def box27136_15_gram55_right : Option (Grid 12) := box27136_15_gram55_rightRows.map Grid.ofRows
private theorem box27136_15_gram55_right_eq : splitChild? row27136Orientation.signs box27136_15_gram55_run0 0 0 3 7 (127224651052932) true = box27136_15_gram55_right := by decide +kernel

private def box27136_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram55_left.bind (run row27136Orientation.signs 14 0xb4a0b0a3ba538491ba51b451b1a5ba51b198b783b9738173b0737143))).map Grid.toRows)
private def box27136_15_gram56_run0 : Option (Grid 12) := box27136_15_gram56_run0Rows.map Grid.ofRows
private theorem box27136_15_gram56_run0_eq : (box27136_15_gram55_left.bind (run row27136Orientation.signs 14 0xb4a0b0a3ba538491ba51b451b1a5ba51b198b783b9738173b0737143)) = box27136_15_gram56_run0 := by decide +kernel

private theorem box27136_15_gram56_run : box27136_15_gram55_left.bind (run row27136Orientation.signs 14 0xb4a0b0a3ba538491ba51b451b1a5ba51b198b783b9738173b0737143) = box27136_15_gram56_run0 :=
  box27136_15_gram56_run0_eq

private def box27136_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram56_run0 0 0 4 7 (-72514345411787) false).map Grid.toRows)
private def box27136_15_gram56_left : Option (Grid 12) := box27136_15_gram56_leftRows.map Grid.ofRows
private theorem box27136_15_gram56_left_eq : splitChild? row27136Orientation.signs box27136_15_gram56_run0 0 0 4 7 (-72514345411787) false = box27136_15_gram56_left := by decide +kernel

private def box27136_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram56_run0 0 0 4 7 (-72514345411787) true).map Grid.toRows)
private def box27136_15_gram56_right : Option (Grid 12) := box27136_15_gram56_rightRows.map Grid.ofRows
private theorem box27136_15_gram56_right_eq : splitChild? row27136Orientation.signs box27136_15_gram56_run0 0 0 4 7 (-72514345411787) true = box27136_15_gram56_right := by decide +kernel

private def box27136_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram56_left.bind (run row27136Orientation.signs 32 0xa1b5ba74b4a0b498b198ba97b784b084a974a174a0749783ba5380438491b9a0b4a0b740b0a971947094b084a974a37493749174a074b48384738173807371437043))).map Grid.toRows)
private def box27136_15_gram57_run0 : Option (Grid 12) := box27136_15_gram57_run0Rows.map Grid.ofRows
private theorem box27136_15_gram57_run0_eq : (box27136_15_gram56_left.bind (run row27136Orientation.signs 32 0xa1b5ba74b4a0b498b198ba97b784b084a974a174a0749783ba5380438491b9a0b4a0b740b0a971947094b084a974a37493749174a074b48384738173807371437043)) = box27136_15_gram57_run0 := by decide +kernel

private def box27136_15_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram57_run0.bind (run row27136Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box27136_15_gram57_run32 : Option (Grid 12) := box27136_15_gram57_run32Rows.map Grid.ofRows
private theorem box27136_15_gram57_run32_eq : (box27136_15_gram57_run0.bind (run row27136Orientation.signs 1 0xa1b5)) = box27136_15_gram57_run32 := by decide +kernel

private theorem box27136_15_gram57_run : box27136_15_gram56_left.bind (run row27136Orientation.signs 33 0xa1b5ba74b4a0b498b198ba97b784b084a974a174a0749783ba5380438491b9a0b4a0b740b0a971947094b084a974a37493749174a074b48384738173807371437043) = box27136_15_gram57_run32 :=
  run_from_eq row27136Orientation.signs 32 1 0xa1b5ba74b4a0b498b198ba97b784b084a974a174a0749783ba5380438491b9a0b4a0b740b0a971947094b084a974a37493749174a074b48384738173807371437043 box27136_15_gram57_run0_eq (box27136_15_gram57_run32_eq)

def box27136_15_gram57 : Tree 12 := .close 33 0xa1b5ba74b4a0b498b198ba97b784b084a974a174a0749783ba5380438491b9a0b4a0b740b0a971947094b084a974a37493749174a074b48384738173807371437043
private theorem box27136_15_gram57_checked : box27136_15_gram57.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram56_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram57_run (by decide +kernel)

private def box27136_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram56_right.bind (run row27136Orientation.signs 11 0xb9a0b4a0b740b0a9ba53a341a041a974a374a1747143))).map Grid.toRows)
private def box27136_15_gram58_run0 : Option (Grid 12) := box27136_15_gram58_run0Rows.map Grid.ofRows
private theorem box27136_15_gram58_run0_eq : (box27136_15_gram56_right.bind (run row27136Orientation.signs 11 0xb9a0b4a0b740b0a9ba53a341a041a974a374a1747143)) = box27136_15_gram58_run0 := by decide +kernel

private theorem box27136_15_gram58_run : box27136_15_gram56_right.bind (run row27136Orientation.signs 11 0xb9a0b4a0b740b0a9ba53a341a041a974a374a1747143) = box27136_15_gram58_run0 :=
  box27136_15_gram58_run0_eq

private def box27136_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram58_run0 0 0 3 7 (124475510833048) false).map Grid.toRows)
private def box27136_15_gram58_left : Option (Grid 12) := box27136_15_gram58_leftRows.map Grid.ofRows
private theorem box27136_15_gram58_left_eq : splitChild? row27136Orientation.signs box27136_15_gram58_run0 0 0 3 7 (124475510833048) false = box27136_15_gram58_left := by decide +kernel

private def box27136_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram58_run0 0 0 3 7 (124475510833048) true).map Grid.toRows)
private def box27136_15_gram58_right : Option (Grid 12) := box27136_15_gram58_rightRows.map Grid.ofRows
private theorem box27136_15_gram58_right_eq : splitChild? row27136Orientation.signs box27136_15_gram58_run0 0 0 3 7 (124475510833048) true = box27136_15_gram58_right := by decide +kernel

private def box27136_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram58_left.bind (run row27136Orientation.signs 13 0xb1a5ba81ba51a840b198b1a5a174a07484738173807371437043))).map Grid.toRows)
private def box27136_15_gram59_run0 : Option (Grid 12) := box27136_15_gram59_run0Rows.map Grid.ofRows
private theorem box27136_15_gram59_run0_eq : (box27136_15_gram58_left.bind (run row27136Orientation.signs 13 0xb1a5ba81ba51a840b198b1a5a174a07484738173807371437043)) = box27136_15_gram59_run0 := by decide +kernel

private theorem box27136_15_gram59_run : box27136_15_gram58_left.bind (run row27136Orientation.signs 13 0xb1a5ba81ba51a840b198b1a5a174a07484738173807371437043) = box27136_15_gram59_run0 :=
  box27136_15_gram59_run0_eq

def box27136_15_gram59 : Tree 12 := .close 13 0xb1a5ba81ba51a840b198b1a5a174a07484738173807371437043
private theorem box27136_15_gram59_checked : box27136_15_gram59.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram59_run (by decide +kernel)

private def box27136_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram58_right.bind (run row27136Orientation.signs 30 0xb1a5ba74b783b4a0b498b398b784b084ba5380438491a341a041b9a0b4a0b198b084a974a3749374a1749174a0749783b48384738173807371437043))).map Grid.toRows)
private def box27136_15_gram60_run0 : Option (Grid 12) := box27136_15_gram60_run0Rows.map Grid.ofRows
private theorem box27136_15_gram60_run0_eq : (box27136_15_gram58_right.bind (run row27136Orientation.signs 30 0xb1a5ba74b783b4a0b498b398b784b084ba5380438491a341a041b9a0b4a0b198b084a974a3749374a1749174a0749783b48384738173807371437043)) = box27136_15_gram60_run0 := by decide +kernel

private theorem box27136_15_gram60_run : box27136_15_gram58_right.bind (run row27136Orientation.signs 30 0xb1a5ba74b783b4a0b498b398b784b084ba5380438491a341a041b9a0b4a0b198b084a974a3749374a1749174a0749783b48384738173807371437043) = box27136_15_gram60_run0 :=
  box27136_15_gram60_run0_eq

def box27136_15_gram60 : Tree 12 := .close 30 0xb1a5ba74b783b4a0b498b398b784b084ba5380438491a341a041b9a0b4a0b198b084a974a3749374a1749174a0749783b48384738173807371437043
private theorem box27136_15_gram60_checked : box27136_15_gram60.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram58_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram60_run (by decide +kernel)

def box27136_15_gram58 : Tree 12 := .split 11 0xb9a0b4a0b740b0a9ba53a341a041a974a374a1747143 3 7 (124475510833048) box27136_15_gram59 box27136_15_gram60
private theorem box27136_15_gram58_checked : box27136_15_gram58.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram56_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram58_run box27136_15_gram58_left_eq box27136_15_gram58_right_eq box27136_15_gram59_checked box27136_15_gram60_checked

def box27136_15_gram56 : Tree 12 := .split 14 0xb4a0b0a3ba538491ba51b451b1a5ba51b198b783b9738173b0737143 4 7 (-72514345411787) box27136_15_gram57 box27136_15_gram58
private theorem box27136_15_gram56_checked : box27136_15_gram56.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram55_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram56_run box27136_15_gram56_left_eq box27136_15_gram56_right_eq box27136_15_gram57_checked box27136_15_gram58_checked

private def box27136_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram55_right.bind (run row27136Orientation.signs 32 0xa29792a6a296a6b3ba539271534163a0219063a9b398a697a2979276a974a6b3b9a354a39783ba537692607254a1978192818271ba512190927063a9b198a697a974a3749374a1749174a07490749783b973817371437043))).map Grid.toRows)
private def box27136_15_gram61_run0 : Option (Grid 12) := box27136_15_gram61_run0Rows.map Grid.ofRows
private theorem box27136_15_gram61_run0_eq : (box27136_15_gram55_right.bind (run row27136Orientation.signs 32 0xa29792a6a296a6b3ba539271534163a0219063a9b398a697a2979276a974a6b3b9a354a39783ba537692607254a1978192818271ba512190927063a9b198a697a974a3749374a1749174a07490749783b973817371437043)) = box27136_15_gram61_run0 := by decide +kernel

private def box27136_15_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram61_run0.bind (run row27136Orientation.signs 12 0xa29792a6a296a6b3ba539271534163a0219063a9b398a697))).map Grid.toRows)
private def box27136_15_gram61_run32 : Option (Grid 12) := box27136_15_gram61_run32Rows.map Grid.ofRows
private theorem box27136_15_gram61_run32_eq : (box27136_15_gram61_run0.bind (run row27136Orientation.signs 12 0xa29792a6a296a6b3ba539271534163a0219063a9b398a697)) = box27136_15_gram61_run32 := by decide +kernel

private theorem box27136_15_gram61_run : box27136_15_gram55_right.bind (run row27136Orientation.signs 44 0xa29792a6a296a6b3ba539271534163a0219063a9b398a697a2979276a974a6b3b9a354a39783ba537692607254a1978192818271ba512190927063a9b198a697a974a3749374a1749174a07490749783b973817371437043) = box27136_15_gram61_run32 :=
  run_from_eq row27136Orientation.signs 32 12 0xa29792a6a296a6b3ba539271534163a0219063a9b398a697a2979276a974a6b3b9a354a39783ba537692607254a1978192818271ba512190927063a9b198a697a974a3749374a1749174a07490749783b973817371437043 box27136_15_gram61_run0_eq (box27136_15_gram61_run32_eq)

def box27136_15_gram61 : Tree 12 := .close 44 0xa29792a6a296a6b3ba539271534163a0219063a9b398a697a2979276a974a6b3b9a354a39783ba537692607254a1978192818271ba512190927063a9b198a697a974a3749374a1749174a07490749783b973817371437043
private theorem box27136_15_gram61_checked : box27136_15_gram61.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram61_run (by decide +kernel)

def box27136_15_gram55 : Tree 12 := .split 14 0xb05176929271504121909276769254a192712190a1749174a0747143 3 7 (127224651052932) box27136_15_gram56 box27136_15_gram61
private theorem box27136_15_gram55_checked : box27136_15_gram55.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram53_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram55_run box27136_15_gram55_left_eq box27136_15_gram55_right_eq box27136_15_gram56_checked box27136_15_gram61_checked

def box27136_15_gram53 : Tree 12 := .split 3 0x927676929783 4 7 (-75794189523955) box27136_15_gram54 box27136_15_gram55
private theorem box27136_15_gram53_checked : box27136_15_gram53.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram52_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram53_run box27136_15_gram53_left_eq box27136_15_gram53_right_eq box27136_15_gram54_checked box27136_15_gram55_checked

private def box27136_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram52_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_15_gram62_run0 : Option (Grid 12) := box27136_15_gram62_run0Rows.map Grid.ofRows
private theorem box27136_15_gram62_run0_eq : (box27136_15_gram52_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_15_gram62_run0 := by decide +kernel

private theorem box27136_15_gram62_run : box27136_15_gram52_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_15_gram62_run0 :=
  box27136_15_gram62_run0_eq

def box27136_15_gram62 : Tree 12 := .close 1 0x7043
private theorem box27136_15_gram62_checked : box27136_15_gram62.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram62_run (by decide +kernel)

def box27136_15_gram52 : Tree 12 := .split 15 0x90432180b1a563947194a0947094a9749374a17482738073714370433210 3 7 (132722931492699) box27136_15_gram53 box27136_15_gram62
private theorem box27136_15_gram52_checked : box27136_15_gram52.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram51_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram52_run box27136_15_gram52_left_eq box27136_15_gram52_right_eq box27136_15_gram53_checked box27136_15_gram62_checked

private def box27136_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram51_right.bind (run row27136Orientation.signs 2 0xa194a974))).map Grid.toRows)
private def box27136_15_gram63_run0 : Option (Grid 12) := box27136_15_gram63_run0Rows.map Grid.ofRows
private theorem box27136_15_gram63_run0_eq : (box27136_15_gram51_right.bind (run row27136Orientation.signs 2 0xa194a974)) = box27136_15_gram63_run0 := by decide +kernel

private theorem box27136_15_gram63_run : box27136_15_gram51_right.bind (run row27136Orientation.signs 2 0xa194a974) = box27136_15_gram63_run0 :=
  box27136_15_gram63_run0_eq

private def box27136_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram63_run0 0 0 3 7 (132722931492699) false).map Grid.toRows)
private def box27136_15_gram63_left : Option (Grid 12) := box27136_15_gram63_leftRows.map Grid.ofRows
private theorem box27136_15_gram63_left_eq : splitChild? row27136Orientation.signs box27136_15_gram63_run0 0 0 3 7 (132722931492699) false = box27136_15_gram63_left := by decide +kernel

private def box27136_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram63_run0 0 0 3 7 (132722931492699) true).map Grid.toRows)
private def box27136_15_gram63_right : Option (Grid 12) := box27136_15_gram63_rightRows.map Grid.ofRows
private theorem box27136_15_gram63_right_eq : splitChild? row27136Orientation.signs box27136_15_gram63_run0 0 0 3 7 (132722931492699) true = box27136_15_gram63_right := by decide +kernel

private def box27136_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram63_left.bind (run row27136Orientation.signs 3 0x218082738073))).map Grid.toRows)
private def box27136_15_gram64_run0 : Option (Grid 12) := box27136_15_gram64_run0Rows.map Grid.ofRows
private theorem box27136_15_gram64_run0_eq : (box27136_15_gram63_left.bind (run row27136Orientation.signs 3 0x218082738073)) = box27136_15_gram64_run0 := by decide +kernel

private theorem box27136_15_gram64_run : box27136_15_gram63_left.bind (run row27136Orientation.signs 3 0x218082738073) = box27136_15_gram64_run0 :=
  box27136_15_gram64_run0_eq

private def box27136_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram64_run0 0 0 4 7 (-62674813075283) false).map Grid.toRows)
private def box27136_15_gram64_left : Option (Grid 12) := box27136_15_gram64_leftRows.map Grid.ofRows
private theorem box27136_15_gram64_left_eq : splitChild? row27136Orientation.signs box27136_15_gram64_run0 0 0 4 7 (-62674813075283) false = box27136_15_gram64_left := by decide +kernel

private def box27136_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram64_run0 0 0 4 7 (-62674813075283) true).map Grid.toRows)
private def box27136_15_gram64_right : Option (Grid 12) := box27136_15_gram64_rightRows.map Grid.ofRows
private theorem box27136_15_gram64_right_eq : splitChild? row27136Orientation.signs box27136_15_gram64_run0 0 0 4 7 (-62674813075283) true = box27136_15_gram64_right := by decide +kernel

private def box27136_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram64_left.bind (run row27136Orientation.signs 5 0xb1a563947194a0949374))).map Grid.toRows)
private def box27136_15_gram65_run0 : Option (Grid 12) := box27136_15_gram65_run0Rows.map Grid.ofRows
private theorem box27136_15_gram65_run0_eq : (box27136_15_gram64_left.bind (run row27136Orientation.signs 5 0xb1a563947194a0949374)) = box27136_15_gram65_run0 := by decide +kernel

private theorem box27136_15_gram65_run : box27136_15_gram64_left.bind (run row27136Orientation.signs 5 0xb1a563947194a0949374) = box27136_15_gram65_run0 :=
  box27136_15_gram65_run0_eq

private def box27136_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram65_run0 0 0 3 7 (127224651052932) false).map Grid.toRows)
private def box27136_15_gram65_left : Option (Grid 12) := box27136_15_gram65_leftRows.map Grid.ofRows
private theorem box27136_15_gram65_left_eq : splitChild? row27136Orientation.signs box27136_15_gram65_run0 0 0 3 7 (127224651052932) false = box27136_15_gram65_left := by decide +kernel

private def box27136_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram65_run0 0 0 3 7 (127224651052932) true).map Grid.toRows)
private def box27136_15_gram65_right : Option (Grid 12) := box27136_15_gram65_rightRows.map Grid.ofRows
private theorem box27136_15_gram65_right_eq : splitChild? row27136Orientation.signs box27136_15_gram65_run0 0 0 3 7 (127224651052932) true = box27136_15_gram65_right := by decide +kernel

private def box27136_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram65_left.bind (run row27136Orientation.signs 21 0xa1b5ba40b498b198b9a38473b073ba53ba518430b198b087a1749174a074b783b9738173807371437043))).map Grid.toRows)
private def box27136_15_gram66_run0 : Option (Grid 12) := box27136_15_gram66_run0Rows.map Grid.ofRows
private theorem box27136_15_gram66_run0_eq : (box27136_15_gram65_left.bind (run row27136Orientation.signs 21 0xa1b5ba40b498b198b9a38473b073ba53ba518430b198b087a1749174a074b783b9738173807371437043)) = box27136_15_gram66_run0 := by decide +kernel

private theorem box27136_15_gram66_run : box27136_15_gram65_left.bind (run row27136Orientation.signs 21 0xa1b5ba40b498b198b9a38473b073ba53ba518430b198b087a1749174a074b783b9738173807371437043) = box27136_15_gram66_run0 :=
  box27136_15_gram66_run0_eq

def box27136_15_gram66 : Tree 12 := .close 21 0xa1b5ba40b498b198b9a38473b073ba53ba518430b198b087a1749174a074b783b9738173807371437043
private theorem box27136_15_gram66_checked : box27136_15_gram66.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram65_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram66_run (by decide +kernel)

private def box27136_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram65_right.bind (run row27136Orientation.signs 5 0x92767692978390439374))).map Grid.toRows)
private def box27136_15_gram67_run0 : Option (Grid 12) := box27136_15_gram67_run0Rows.map Grid.ofRows
private theorem box27136_15_gram67_run0_eq : (box27136_15_gram65_right.bind (run row27136Orientation.signs 5 0x92767692978390439374)) = box27136_15_gram67_run0 := by decide +kernel

private theorem box27136_15_gram67_run : box27136_15_gram65_right.bind (run row27136Orientation.signs 5 0x92767692978390439374) = box27136_15_gram67_run0 :=
  box27136_15_gram67_run0_eq

private def box27136_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram67_run0 0 0 4 7 (-65954657187451) false).map Grid.toRows)
private def box27136_15_gram67_left : Option (Grid 12) := box27136_15_gram67_leftRows.map Grid.ofRows
private theorem box27136_15_gram67_left_eq : splitChild? row27136Orientation.signs box27136_15_gram67_run0 0 0 4 7 (-65954657187451) false = box27136_15_gram67_left := by decide +kernel

private def box27136_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram67_run0 0 0 4 7 (-65954657187451) true).map Grid.toRows)
private def box27136_15_gram67_right : Option (Grid 12) := box27136_15_gram67_rightRows.map Grid.ofRows
private theorem box27136_15_gram67_right_eq : splitChild? row27136Orientation.signs box27136_15_gram67_run0 0 0 4 7 (-65954657187451) true = box27136_15_gram67_right := by decide +kernel

private def box27136_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram67_left.bind (run row27136Orientation.signs 32 0x706276a960a9a697a6b363a0762063a960a9a697a6b3607263a0762060a9a6977621219061a961979276a6b37692927163a02190a69792766174a6b3ba53769260729271ba512190612063a960a9b198a69764979276a974a174a074b9a397838173769292712190b1a571947094a974a3749374a1749174907471437043))).map Grid.toRows)
private def box27136_15_gram68_run0 : Option (Grid 12) := box27136_15_gram68_run0Rows.map Grid.ofRows
private theorem box27136_15_gram68_run0_eq : (box27136_15_gram67_left.bind (run row27136Orientation.signs 32 0x706276a960a9a697a6b363a0762063a960a9a697a6b3607263a0762060a9a6977621219061a961979276a6b37692927163a02190a69792766174a6b3ba53769260729271ba512190612063a960a9b198a69764979276a974a174a074b9a397838173769292712190b1a571947094a974a3749374a1749174907471437043)) = box27136_15_gram68_run0 := by decide +kernel

private def box27136_15_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram68_run0.bind (run row27136Orientation.signs 31 0x706276a960a9a697a6b363a0762063a960a9a697a6b3607263a0762060a9a6977621219061a961979276a6b37692927163a02190a69792766174a6b3ba53))).map Grid.toRows)
private def box27136_15_gram68_run32 : Option (Grid 12) := box27136_15_gram68_run32Rows.map Grid.ofRows
private theorem box27136_15_gram68_run32_eq : (box27136_15_gram68_run0.bind (run row27136Orientation.signs 31 0x706276a960a9a697a6b363a0762063a960a9a697a6b3607263a0762060a9a6977621219061a961979276a6b37692927163a02190a69792766174a6b3ba53)) = box27136_15_gram68_run32 := by decide +kernel

private theorem box27136_15_gram68_run : box27136_15_gram67_left.bind (run row27136Orientation.signs 63 0x706276a960a9a697a6b363a0762063a960a9a697a6b3607263a0762060a9a6977621219061a961979276a6b37692927163a02190a69792766174a6b3ba53769260729271ba512190612063a960a9b198a69764979276a974a174a074b9a397838173769292712190b1a571947094a974a3749374a1749174907471437043) = box27136_15_gram68_run32 :=
  run_from_eq row27136Orientation.signs 32 31 0x706276a960a9a697a6b363a0762063a960a9a697a6b3607263a0762060a9a6977621219061a961979276a6b37692927163a02190a69792766174a6b3ba53769260729271ba512190612063a960a9b198a69764979276a974a174a074b9a397838173769292712190b1a571947094a974a3749374a1749174907471437043 box27136_15_gram68_run0_eq (box27136_15_gram68_run32_eq)

def box27136_15_gram68 : Tree 12 := .close 63 0x706276a960a9a697a6b363a0762063a960a9a697a6b3607263a0762060a9a6977621219061a961979276a6b37692927163a02190a69792766174a6b3ba53769260729271ba512190612063a960a9b198a69764979276a974a174a074b9a397838173769292712190b1a571947094a974a3749374a1749174907471437043
private theorem box27136_15_gram68_checked : box27136_15_gram68.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram67_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram68_run (by decide +kernel)

private def box27136_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram67_right.bind (run row27136Orientation.signs 26 0xb9a3ba53ba51b198a697b9a376929271ba512190b198b9a3b051a97450a397818471a341a0417041b1a5a374a174917481737143))).map Grid.toRows)
private def box27136_15_gram69_run0 : Option (Grid 12) := box27136_15_gram69_run0Rows.map Grid.ofRows
private theorem box27136_15_gram69_run0_eq : (box27136_15_gram67_right.bind (run row27136Orientation.signs 26 0xb9a3ba53ba51b198a697b9a376929271ba512190b198b9a3b051a97450a397818471a341a0417041b1a5a374a174917481737143)) = box27136_15_gram69_run0 := by decide +kernel

private theorem box27136_15_gram69_run : box27136_15_gram67_right.bind (run row27136Orientation.signs 26 0xb9a3ba53ba51b198a697b9a376929271ba512190b198b9a3b051a97450a397818471a341a0417041b1a5a374a174917481737143) = box27136_15_gram69_run0 :=
  box27136_15_gram69_run0_eq

private def box27136_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram69_run0 0 0 3 7 (129973791272815) false).map Grid.toRows)
private def box27136_15_gram69_left : Option (Grid 12) := box27136_15_gram69_leftRows.map Grid.ofRows
private theorem box27136_15_gram69_left_eq : splitChild? row27136Orientation.signs box27136_15_gram69_run0 0 0 3 7 (129973791272815) false = box27136_15_gram69_left := by decide +kernel

private def box27136_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram69_run0 0 0 3 7 (129973791272815) true).map Grid.toRows)
private def box27136_15_gram69_right : Option (Grid 12) := box27136_15_gram69_rightRows.map Grid.ofRows
private theorem box27136_15_gram69_right_eq : splitChild? row27136Orientation.signs box27136_15_gram69_run0 0 0 3 7 (129973791272815) true = box27136_15_gram69_right := by decide +kernel

private def box27136_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram69_left.bind (run row27136Orientation.signs 15 0xb7a4b784ba51b4a0ba40b498b198b1a5a174a07484738173b07371437043))).map Grid.toRows)
private def box27136_15_gram70_run0 : Option (Grid 12) := box27136_15_gram70_run0Rows.map Grid.ofRows
private theorem box27136_15_gram70_run0_eq : (box27136_15_gram69_left.bind (run row27136Orientation.signs 15 0xb7a4b784ba51b4a0ba40b498b198b1a5a174a07484738173b07371437043)) = box27136_15_gram70_run0 := by decide +kernel

private theorem box27136_15_gram70_run : box27136_15_gram69_left.bind (run row27136Orientation.signs 15 0xb7a4b784ba51b4a0ba40b498b198b1a5a174a07484738173b07371437043) = box27136_15_gram70_run0 :=
  box27136_15_gram70_run0_eq

def box27136_15_gram70 : Tree 12 := .close 15 0xb7a4b784ba51b4a0ba40b498b198b1a5a174a07484738173b07371437043
private theorem box27136_15_gram70_checked : box27136_15_gram70.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram69_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram70_run (by decide +kernel)

private def box27136_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram69_right.bind (run row27136Orientation.signs 19 0x706276a960a9a697a974a6b3ba537692978192818271218063a9a37493748173807371437043))).map Grid.toRows)
private def box27136_15_gram71_run0 : Option (Grid 12) := box27136_15_gram71_run0Rows.map Grid.ofRows
private theorem box27136_15_gram71_run0_eq : (box27136_15_gram69_right.bind (run row27136Orientation.signs 19 0x706276a960a9a697a974a6b3ba537692978192818271218063a9a37493748173807371437043)) = box27136_15_gram71_run0 := by decide +kernel

private theorem box27136_15_gram71_run : box27136_15_gram69_right.bind (run row27136Orientation.signs 19 0x706276a960a9a697a974a6b3ba537692978192818271218063a9a37493748173807371437043) = box27136_15_gram71_run0 :=
  box27136_15_gram71_run0_eq

def box27136_15_gram71 : Tree 12 := .close 19 0x706276a960a9a697a974a6b3ba537692978192818271218063a9a37493748173807371437043
private theorem box27136_15_gram71_checked : box27136_15_gram71.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram69_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram71_run (by decide +kernel)

def box27136_15_gram69 : Tree 12 := .split 26 0xb9a3ba53ba51b198a697b9a376929271ba512190b198b9a3b051a97450a397818471a341a0417041b1a5a374a174917481737143 3 7 (129973791272815) box27136_15_gram70 box27136_15_gram71
private theorem box27136_15_gram69_checked : box27136_15_gram69.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram67_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram69_run box27136_15_gram69_left_eq box27136_15_gram69_right_eq box27136_15_gram70_checked box27136_15_gram71_checked

def box27136_15_gram67 : Tree 12 := .split 5 0x92767692978390439374 4 7 (-65954657187451) box27136_15_gram68 box27136_15_gram69
private theorem box27136_15_gram67_checked : box27136_15_gram67.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram65_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram67_run box27136_15_gram67_left_eq box27136_15_gram67_right_eq box27136_15_gram68_checked box27136_15_gram69_checked

def box27136_15_gram65 : Tree 12 := .split 5 0xb1a563947194a0949374 3 7 (127224651052932) box27136_15_gram66 box27136_15_gram67
private theorem box27136_15_gram65_checked : box27136_15_gram65.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram64_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram65_run box27136_15_gram65_left_eq box27136_15_gram65_right_eq box27136_15_gram66_checked box27136_15_gram67_checked

private def box27136_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram64_right.bind (run row27136Orientation.signs 10 0xa074a0418430b1a571a49374a174807371437043))).map Grid.toRows)
private def box27136_15_gram72_run0 : Option (Grid 12) := box27136_15_gram72_run0Rows.map Grid.ofRows
private theorem box27136_15_gram72_run0_eq : (box27136_15_gram64_right.bind (run row27136Orientation.signs 10 0xa074a0418430b1a571a49374a174807371437043)) = box27136_15_gram72_run0 := by decide +kernel

private theorem box27136_15_gram72_run : box27136_15_gram64_right.bind (run row27136Orientation.signs 10 0xa074a0418430b1a571a49374a174807371437043) = box27136_15_gram72_run0 :=
  box27136_15_gram72_run0_eq

private def box27136_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram72_run0 0 0 3 7 (127224651052932) false).map Grid.toRows)
private def box27136_15_gram72_left : Option (Grid 12) := box27136_15_gram72_leftRows.map Grid.ofRows
private theorem box27136_15_gram72_left_eq : splitChild? row27136Orientation.signs box27136_15_gram72_run0 0 0 3 7 (127224651052932) false = box27136_15_gram72_left := by decide +kernel

private def box27136_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram72_run0 0 0 3 7 (127224651052932) true).map Grid.toRows)
private def box27136_15_gram72_right : Option (Grid 12) := box27136_15_gram72_rightRows.map Grid.ofRows
private theorem box27136_15_gram72_right_eq : splitChild? row27136Orientation.signs box27136_15_gram72_run0 0 0 3 7 (127224651052932) true = box27136_15_gram72_right := by decide +kernel

private def box27136_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram72_left.bind (run row27136Orientation.signs 24 0xb3a4b4a3ba51b498b198b4a5b1a5a3749174b9a3ba53814354a19781ba51a340b198a174a074b9738473817371437043))).map Grid.toRows)
private def box27136_15_gram73_run0 : Option (Grid 12) := box27136_15_gram73_run0Rows.map Grid.ofRows
private theorem box27136_15_gram73_run0_eq : (box27136_15_gram72_left.bind (run row27136Orientation.signs 24 0xb3a4b4a3ba51b498b198b4a5b1a5a3749174b9a3ba53814354a19781ba51a340b198a174a074b9738473817371437043)) = box27136_15_gram73_run0 := by decide +kernel

private theorem box27136_15_gram73_run : box27136_15_gram72_left.bind (run row27136Orientation.signs 24 0xb3a4b4a3ba51b498b198b4a5b1a5a3749174b9a3ba53814354a19781ba51a340b198a174a074b9738473817371437043) = box27136_15_gram73_run0 :=
  box27136_15_gram73_run0_eq

def box27136_15_gram73 : Tree 12 := .close 24 0xb3a4b4a3ba51b498b198b4a5b1a5a3749174b9a3ba53814354a19781ba51a340b198a174a074b9738473817371437043
private theorem box27136_15_gram73_checked : box27136_15_gram73.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram72_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram73_run (by decide +kernel)

private def box27136_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram72_right.bind (run row27136Orientation.signs 32 0xba74b4a1b781ba51b721b296a1b5b1a5928182712180ba40b498b198b9a3b0a3ba538143ba51b051b198a97491748473b07381438043b982978192818271a34121808430b783847382738173807371437043))).map Grid.toRows)
private def box27136_15_gram74_run0 : Option (Grid 12) := box27136_15_gram74_run0Rows.map Grid.ofRows
private theorem box27136_15_gram74_run0_eq : (box27136_15_gram72_right.bind (run row27136Orientation.signs 32 0xba74b4a1b781ba51b721b296a1b5b1a5928182712180ba40b498b198b9a3b0a3ba538143ba51b051b198a97491748473b07381438043b982978192818271a34121808430b783847382738173807371437043)) = box27136_15_gram74_run0 := by decide +kernel

private def box27136_15_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram74_run0.bind (run row27136Orientation.signs 9 0xba74b4a1b781ba51b721b296a1b5b1a59281))).map Grid.toRows)
private def box27136_15_gram74_run32 : Option (Grid 12) := box27136_15_gram74_run32Rows.map Grid.ofRows
private theorem box27136_15_gram74_run32_eq : (box27136_15_gram74_run0.bind (run row27136Orientation.signs 9 0xba74b4a1b781ba51b721b296a1b5b1a59281)) = box27136_15_gram74_run32 := by decide +kernel

private theorem box27136_15_gram74_run : box27136_15_gram72_right.bind (run row27136Orientation.signs 41 0xba74b4a1b781ba51b721b296a1b5b1a5928182712180ba40b498b198b9a3b0a3ba538143ba51b051b198a97491748473b07381438043b982978192818271a34121808430b783847382738173807371437043) = box27136_15_gram74_run32 :=
  run_from_eq row27136Orientation.signs 32 9 0xba74b4a1b781ba51b721b296a1b5b1a5928182712180ba40b498b198b9a3b0a3ba538143ba51b051b198a97491748473b07381438043b982978192818271a34121808430b783847382738173807371437043 box27136_15_gram74_run0_eq (box27136_15_gram74_run32_eq)

def box27136_15_gram74 : Tree 12 := .close 41 0xba74b4a1b781ba51b721b296a1b5b1a5928182712180ba40b498b198b9a3b0a3ba538143ba51b051b198a97491748473b07381438043b982978192818271a34121808430b783847382738173807371437043
private theorem box27136_15_gram74_checked : box27136_15_gram74.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram72_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram74_run (by decide +kernel)

def box27136_15_gram72 : Tree 12 := .split 10 0xa074a0418430b1a571a49374a174807371437043 3 7 (127224651052932) box27136_15_gram73 box27136_15_gram74
private theorem box27136_15_gram72_checked : box27136_15_gram72.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram64_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram72_run box27136_15_gram72_left_eq box27136_15_gram72_right_eq box27136_15_gram73_checked box27136_15_gram74_checked

def box27136_15_gram64 : Tree 12 := .split 3 0x218082738073 4 7 (-62674813075283) box27136_15_gram65 box27136_15_gram72
private theorem box27136_15_gram64_checked : box27136_15_gram64.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram63_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram64_run box27136_15_gram64_left_eq box27136_15_gram64_right_eq box27136_15_gram65_checked box27136_15_gram72_checked

private def box27136_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram63_right.bind (run row27136Orientation.signs 9 0x90436072a041218063949374827380737043))).map Grid.toRows)
private def box27136_15_gram75_run0 : Option (Grid 12) := box27136_15_gram75_run0Rows.map Grid.ofRows
private theorem box27136_15_gram75_run0_eq : (box27136_15_gram63_right.bind (run row27136Orientation.signs 9 0x90436072a041218063949374827380737043)) = box27136_15_gram75_run0 := by decide +kernel

private theorem box27136_15_gram75_run : box27136_15_gram63_right.bind (run row27136Orientation.signs 9 0x90436072a041218063949374827380737043) = box27136_15_gram75_run0 :=
  box27136_15_gram75_run0_eq

private def box27136_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram75_run0 0 0 4 7 (-62674813075283) false).map Grid.toRows)
private def box27136_15_gram75_left : Option (Grid 12) := box27136_15_gram75_leftRows.map Grid.ofRows
private theorem box27136_15_gram75_left_eq : splitChild? row27136Orientation.signs box27136_15_gram75_run0 0 0 4 7 (-62674813075283) false = box27136_15_gram75_left := by decide +kernel

private def box27136_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram75_run0 0 0 4 7 (-62674813075283) true).map Grid.toRows)
private def box27136_15_gram75_right : Option (Grid 12) := box27136_15_gram75_rightRows.map Grid.ofRows
private theorem box27136_15_gram75_right_eq : splitChild? row27136Orientation.signs box27136_15_gram75_run0 0 0 4 7 (-62674813075283) true = box27136_15_gram75_right := by decide +kernel

private def box27136_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram75_left.bind (run row27136Orientation.signs 32 0x706276a960a9a697a6b363a0762063a960a9a697a974a6b3ba537692607297819271ba51219063a9b198a697a97481437692b9828491927121909276a17497837692b1a57194a3749374a1749174a07490748473817371437043))).map Grid.toRows)
private def box27136_15_gram76_run0 : Option (Grid 12) := box27136_15_gram76_run0Rows.map Grid.ofRows
private theorem box27136_15_gram76_run0_eq : (box27136_15_gram75_left.bind (run row27136Orientation.signs 32 0x706276a960a9a697a6b363a0762063a960a9a697a974a6b3ba537692607297819271ba51219063a9b198a697a97481437692b9828491927121909276a17497837692b1a57194a3749374a1749174a07490748473817371437043)) = box27136_15_gram76_run0 := by decide +kernel

private def box27136_15_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram76_run0.bind (run row27136Orientation.signs 13 0x706276a960a9a697a6b363a0762063a960a9a697a974a6b3ba53))).map Grid.toRows)
private def box27136_15_gram76_run32 : Option (Grid 12) := box27136_15_gram76_run32Rows.map Grid.ofRows
private theorem box27136_15_gram76_run32_eq : (box27136_15_gram76_run0.bind (run row27136Orientation.signs 13 0x706276a960a9a697a6b363a0762063a960a9a697a974a6b3ba53)) = box27136_15_gram76_run32 := by decide +kernel

private theorem box27136_15_gram76_run : box27136_15_gram75_left.bind (run row27136Orientation.signs 45 0x706276a960a9a697a6b363a0762063a960a9a697a974a6b3ba537692607297819271ba51219063a9b198a697a97481437692b9828491927121909276a17497837692b1a57194a3749374a1749174a07490748473817371437043) = box27136_15_gram76_run32 :=
  run_from_eq row27136Orientation.signs 32 13 0x706276a960a9a697a6b363a0762063a960a9a697a974a6b3ba537692607297819271ba51219063a9b198a697a97481437692b9828491927121909276a17497837692b1a57194a3749374a1749174a07490748473817371437043 box27136_15_gram76_run0_eq (box27136_15_gram76_run32_eq)

def box27136_15_gram76 : Tree 12 := .close 45 0x706276a960a9a697a6b363a0762063a960a9a697a974a6b3ba537692607297819271ba51219063a9b198a697a97481437692b9828491927121909276a17497837692b1a57194a3749374a1749174a07490748473817371437043
private theorem box27136_15_gram76_checked : box27136_15_gram76.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram75_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram76_run (by decide +kernel)

private theorem box27136_15_gram77_run : box27136_15_gram75_right.bind (run row27136Orientation.signs 0 0x0) = box27136_15_gram75_right :=
  run_from_zero row27136Orientation.signs 0 box27136_15_gram75_right

private def box27136_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram75_right 0 0 3 7 (138221211932466) false).map Grid.toRows)
private def box27136_15_gram77_left : Option (Grid 12) := box27136_15_gram77_leftRows.map Grid.ofRows
private theorem box27136_15_gram77_left_eq : splitChild? row27136Orientation.signs box27136_15_gram75_right 0 0 3 7 (138221211932466) false = box27136_15_gram77_left := by decide +kernel

private def box27136_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram75_right 0 0 3 7 (138221211932466) true).map Grid.toRows)
private def box27136_15_gram77_right : Option (Grid 12) := box27136_15_gram77_rightRows.map Grid.ofRows
private theorem box27136_15_gram77_right_eq : splitChild? row27136Orientation.signs box27136_15_gram75_right 0 0 3 7 (138221211932466) true = box27136_15_gram77_right := by decide +kernel

private def box27136_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram77_left.bind (run row27136Orientation.signs 6 0x927680437692847382733270))).map Grid.toRows)
private def box27136_15_gram78_run0 : Option (Grid 12) := box27136_15_gram78_run0Rows.map Grid.ofRows
private theorem box27136_15_gram78_run0_eq : (box27136_15_gram77_left.bind (run row27136Orientation.signs 6 0x927680437692847382733270)) = box27136_15_gram78_run0 := by decide +kernel

private theorem box27136_15_gram78_run : box27136_15_gram77_left.bind (run row27136Orientation.signs 6 0x927680437692847382733270) = box27136_15_gram78_run0 :=
  box27136_15_gram78_run0_eq

private def box27136_15_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram78_run0 0 0 4 7 (-59394968963115) false).map Grid.toRows)
private def box27136_15_gram78_left : Option (Grid 12) := box27136_15_gram78_leftRows.map Grid.ofRows
private theorem box27136_15_gram78_left_eq : splitChild? row27136Orientation.signs box27136_15_gram78_run0 0 0 4 7 (-59394968963115) false = box27136_15_gram78_left := by decide +kernel

private def box27136_15_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram78_run0 0 0 4 7 (-59394968963115) true).map Grid.toRows)
private def box27136_15_gram78_right : Option (Grid 12) := box27136_15_gram78_rightRows.map Grid.ofRows
private theorem box27136_15_gram78_right_eq : splitChild? row27136Orientation.signs box27136_15_gram78_run0 0 0 4 7 (-59394968963115) true = box27136_15_gram78_right := by decide +kernel

private def box27136_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram78_left.bind (run row27136Orientation.signs 11 0x9276b9a376929271219097837194a974a37493747143))).map Grid.toRows)
private def box27136_15_gram79_run0 : Option (Grid 12) := box27136_15_gram79_run0Rows.map Grid.ofRows
private theorem box27136_15_gram79_run0_eq : (box27136_15_gram78_left.bind (run row27136Orientation.signs 11 0x9276b9a376929271219097837194a974a37493747143)) = box27136_15_gram79_run0 := by decide +kernel

private theorem box27136_15_gram79_run : box27136_15_gram78_left.bind (run row27136Orientation.signs 11 0x9276b9a376929271219097837194a974a37493747143) = box27136_15_gram79_run0 :=
  box27136_15_gram79_run0_eq

private def box27136_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram79_run0 0 0 3 7 (135472071712582) false).map Grid.toRows)
private def box27136_15_gram79_left : Option (Grid 12) := box27136_15_gram79_leftRows.map Grid.ofRows
private theorem box27136_15_gram79_left_eq : splitChild? row27136Orientation.signs box27136_15_gram79_run0 0 0 3 7 (135472071712582) false = box27136_15_gram79_left := by decide +kernel

private def box27136_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram79_run0 0 0 3 7 (135472071712582) true).map Grid.toRows)
private def box27136_15_gram79_right : Option (Grid 12) := box27136_15_gram79_rightRows.map Grid.ofRows
private theorem box27136_15_gram79_right_eq : splitChild? row27136Orientation.signs box27136_15_gram79_run0 0 0 3 7 (135472071712582) true = box27136_15_gram79_right := by decide +kernel

private def box27136_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram79_left.bind (run row27136Orientation.signs 26 0x706276a960a9a697a974a6b3ba53769297819271ba512180637063a960a9b198a697b1a5a974a174917497838173807371437043))).map Grid.toRows)
private def box27136_15_gram80_run0 : Option (Grid 12) := box27136_15_gram80_run0Rows.map Grid.ofRows
private theorem box27136_15_gram80_run0_eq : (box27136_15_gram79_left.bind (run row27136Orientation.signs 26 0x706276a960a9a697a974a6b3ba53769297819271ba512180637063a960a9b198a697b1a5a974a174917497838173807371437043)) = box27136_15_gram80_run0 := by decide +kernel

private theorem box27136_15_gram80_run : box27136_15_gram79_left.bind (run row27136Orientation.signs 26 0x706276a960a9a697a974a6b3ba53769297819271ba512180637063a960a9b198a697b1a5a974a174917497838173807371437043) = box27136_15_gram80_run0 :=
  box27136_15_gram80_run0_eq

def box27136_15_gram80 : Tree 12 := .close 26 0x706276a960a9a697a974a6b3ba53769297819271ba512180637063a960a9b198a697b1a5a974a174917497838173807371437043
private theorem box27136_15_gram80_checked : box27136_15_gram80.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram79_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram80_run (by decide +kernel)

private def box27136_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram79_right.bind (run row27136Orientation.signs 32 0x4096907660727062762076a964a960a9a6976497a974a6b3ba5376926072978192818271ba51218063a9b198a697b1a5a974a3749374a1749174a074907497838173807371437043))).map Grid.toRows)
private def box27136_15_gram81_run0 : Option (Grid 12) := box27136_15_gram81_run0Rows.map Grid.ofRows
private theorem box27136_15_gram81_run0_eq : (box27136_15_gram79_right.bind (run row27136Orientation.signs 32 0x4096907660727062762076a964a960a9a6976497a974a6b3ba5376926072978192818271ba51218063a9b198a697b1a5a974a3749374a1749174a074907497838173807371437043)) = box27136_15_gram81_run0 := by decide +kernel

private def box27136_15_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram81_run0.bind (run row27136Orientation.signs 4 0x4096907660727062))).map Grid.toRows)
private def box27136_15_gram81_run32 : Option (Grid 12) := box27136_15_gram81_run32Rows.map Grid.ofRows
private theorem box27136_15_gram81_run32_eq : (box27136_15_gram81_run0.bind (run row27136Orientation.signs 4 0x4096907660727062)) = box27136_15_gram81_run32 := by decide +kernel

private theorem box27136_15_gram81_run : box27136_15_gram79_right.bind (run row27136Orientation.signs 36 0x4096907660727062762076a964a960a9a6976497a974a6b3ba5376926072978192818271ba51218063a9b198a697b1a5a974a3749374a1749174a074907497838173807371437043) = box27136_15_gram81_run32 :=
  run_from_eq row27136Orientation.signs 32 4 0x4096907660727062762076a964a960a9a6976497a974a6b3ba5376926072978192818271ba51218063a9b198a697b1a5a974a3749374a1749174a074907497838173807371437043 box27136_15_gram81_run0_eq (box27136_15_gram81_run32_eq)

def box27136_15_gram81 : Tree 12 := .close 36 0x4096907660727062762076a964a960a9a6976497a974a6b3ba5376926072978192818271ba51218063a9b198a697b1a5a974a3749374a1749174a074907497838173807371437043
private theorem box27136_15_gram81_checked : box27136_15_gram81.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram79_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram81_run (by decide +kernel)

def box27136_15_gram79 : Tree 12 := .split 11 0x9276b9a376929271219097837194a974a37493747143 3 7 (135472071712582) box27136_15_gram80 box27136_15_gram81
private theorem box27136_15_gram79_checked : box27136_15_gram79.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram78_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram79_run box27136_15_gram79_left_eq box27136_15_gram79_right_eq box27136_15_gram80_checked box27136_15_gram81_checked

private def box27136_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram78_right.bind (run row27136Orientation.signs 32 0x40969076907460727062762076a964a960a9a6976497a974a6b3978163a0762060a9a697a974a6b3ba53814376929062978184719271ba51637063a960a9b198a6979276a97481437692b9829781928184718271a3412180a374a1749174a0748173807371437043))).map Grid.toRows)
private def box27136_15_gram82_run0 : Option (Grid 12) := box27136_15_gram82_run0Rows.map Grid.ofRows
private theorem box27136_15_gram82_run0_eq : (box27136_15_gram78_right.bind (run row27136Orientation.signs 32 0x40969076907460727062762076a964a960a9a6976497a974a6b3978163a0762060a9a697a974a6b3ba53814376929062978184719271ba51637063a960a9b198a6979276a97481437692b9829781928184718271a3412180a374a1749174a0748173807371437043)) = box27136_15_gram82_run0 := by decide +kernel

private def box27136_15_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram82_run0.bind (run row27136Orientation.signs 20 0x40969076907460727062762076a964a960a9a6976497a974a6b3978163a0762060a9a697a974a6b3))).map Grid.toRows)
private def box27136_15_gram82_run32 : Option (Grid 12) := box27136_15_gram82_run32Rows.map Grid.ofRows
private theorem box27136_15_gram82_run32_eq : (box27136_15_gram82_run0.bind (run row27136Orientation.signs 20 0x40969076907460727062762076a964a960a9a6976497a974a6b3978163a0762060a9a697a974a6b3)) = box27136_15_gram82_run32 := by decide +kernel

private theorem box27136_15_gram82_run : box27136_15_gram78_right.bind (run row27136Orientation.signs 52 0x40969076907460727062762076a964a960a9a6976497a974a6b3978163a0762060a9a697a974a6b3ba53814376929062978184719271ba51637063a960a9b198a6979276a97481437692b9829781928184718271a3412180a374a1749174a0748173807371437043) = box27136_15_gram82_run32 :=
  run_from_eq row27136Orientation.signs 32 20 0x40969076907460727062762076a964a960a9a6976497a974a6b3978163a0762060a9a697a974a6b3ba53814376929062978184719271ba51637063a960a9b198a6979276a97481437692b9829781928184718271a3412180a374a1749174a0748173807371437043 box27136_15_gram82_run0_eq (box27136_15_gram82_run32_eq)

def box27136_15_gram82 : Tree 12 := .close 52 0x40969076907460727062762076a964a960a9a6976497a974a6b3978163a0762060a9a697a974a6b3ba53814376929062978184719271ba51637063a960a9b198a6979276a97481437692b9829781928184718271a3412180a374a1749174a0748173807371437043
private theorem box27136_15_gram82_checked : box27136_15_gram82.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram78_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram82_run (by decide +kernel)

def box27136_15_gram78 : Tree 12 := .split 6 0x927680437692847382733270 4 7 (-59394968963115) box27136_15_gram79 box27136_15_gram82
private theorem box27136_15_gram78_checked : box27136_15_gram78.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram77_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram78_run box27136_15_gram78_left_eq box27136_15_gram78_right_eq box27136_15_gram79_checked box27136_15_gram82_checked

private def box27136_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram77_right.bind (run row27136Orientation.signs 32 0x706276a960a9a697a6b363a0762063a960a9a697a6b3ba537692607297819271ba5121806370813063a960a9b198a6979276a97480437692b98260729781928182712180b1a5a374a1749174a074907484738173807371437043))).map Grid.toRows)
private def box27136_15_gram83_run0 : Option (Grid 12) := box27136_15_gram83_run0Rows.map Grid.ofRows
private theorem box27136_15_gram83_run0_eq : (box27136_15_gram77_right.bind (run row27136Orientation.signs 32 0x706276a960a9a697a6b363a0762063a960a9a697a6b3ba537692607297819271ba5121806370813063a960a9b198a6979276a97480437692b98260729781928182712180b1a5a374a1749174a074907484738173807371437043)) = box27136_15_gram83_run0 := by decide +kernel

private def box27136_15_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram83_run0.bind (run row27136Orientation.signs 13 0x706276a960a9a697a6b363a0762063a960a9a697a6b3ba537692))).map Grid.toRows)
private def box27136_15_gram83_run32 : Option (Grid 12) := box27136_15_gram83_run32Rows.map Grid.ofRows
private theorem box27136_15_gram83_run32_eq : (box27136_15_gram83_run0.bind (run row27136Orientation.signs 13 0x706276a960a9a697a6b363a0762063a960a9a697a6b3ba537692)) = box27136_15_gram83_run32 := by decide +kernel

private theorem box27136_15_gram83_run : box27136_15_gram77_right.bind (run row27136Orientation.signs 45 0x706276a960a9a697a6b363a0762063a960a9a697a6b3ba537692607297819271ba5121806370813063a960a9b198a6979276a97480437692b98260729781928182712180b1a5a374a1749174a074907484738173807371437043) = box27136_15_gram83_run32 :=
  run_from_eq row27136Orientation.signs 32 13 0x706276a960a9a697a6b363a0762063a960a9a697a6b3ba537692607297819271ba5121806370813063a960a9b198a6979276a97480437692b98260729781928182712180b1a5a374a1749174a074907484738173807371437043 box27136_15_gram83_run0_eq (box27136_15_gram83_run32_eq)

def box27136_15_gram83 : Tree 12 := .close 45 0x706276a960a9a697a6b363a0762063a960a9a697a6b3ba537692607297819271ba5121806370813063a960a9b198a6979276a97480437692b98260729781928182712180b1a5a374a1749174a074907484738173807371437043
private theorem box27136_15_gram83_checked : box27136_15_gram83.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram77_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram83_run (by decide +kernel)

def box27136_15_gram77 : Tree 12 := .split 0 0x0 3 7 (138221211932466) box27136_15_gram78 box27136_15_gram83
private theorem box27136_15_gram77_checked : box27136_15_gram77.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram75_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram77_run box27136_15_gram77_left_eq box27136_15_gram77_right_eq box27136_15_gram78_checked box27136_15_gram83_checked

def box27136_15_gram75 : Tree 12 := .split 9 0x90436072a041218063949374827380737043 4 7 (-62674813075283) box27136_15_gram76 box27136_15_gram77
private theorem box27136_15_gram75_checked : box27136_15_gram75.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram63_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram75_run box27136_15_gram75_left_eq box27136_15_gram75_right_eq box27136_15_gram76_checked box27136_15_gram77_checked

def box27136_15_gram63 : Tree 12 := .split 2 0xa194a974 3 7 (132722931492699) box27136_15_gram64 box27136_15_gram75
private theorem box27136_15_gram63_checked : box27136_15_gram63.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram63_run box27136_15_gram63_left_eq box27136_15_gram63_right_eq box27136_15_gram64_checked box27136_15_gram75_checked

def box27136_15_gram51 : Tree 12 := .split 2 0x80438473 4 7 (-69234501299619) box27136_15_gram52 box27136_15_gram63
private theorem box27136_15_gram51_checked : box27136_15_gram51.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram50_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram51_run box27136_15_gram51_left_eq box27136_15_gram51_right_eq box27136_15_gram52_checked box27136_15_gram63_checked

private def box27136_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram50_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_15_gram84_run0 : Option (Grid 12) := box27136_15_gram84_run0Rows.map Grid.ofRows
private theorem box27136_15_gram84_run0_eq : (box27136_15_gram50_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_15_gram84_run0 := by decide +kernel

private theorem box27136_15_gram84_run : box27136_15_gram50_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_15_gram84_run0 :=
  box27136_15_gram84_run0_eq

def box27136_15_gram84 : Tree 12 := .close 1 0x7043
private theorem box27136_15_gram84_checked : box27136_15_gram84.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram50_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram84_run (by decide +kernel)

def box27136_15_gram50 : Tree 12 := .split 4 0x6497a1947194a974 3 7 (143719492372233) box27136_15_gram51 box27136_15_gram84
theorem box27136_15_gram50_checked : box27136_15_gram50.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram50_run box27136_15_gram50_left_eq box27136_15_gram50_right_eq box27136_15_gram51_checked box27136_15_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
