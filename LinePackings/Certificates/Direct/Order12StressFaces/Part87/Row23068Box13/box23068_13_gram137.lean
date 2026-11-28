module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.Bounds

/-! # Gram checks for row 23068 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram121_right.bind (run row23068Orientation.signs 3 0x81b5ba81b781))).map Grid.toRows)
private def box23068_13_gram137_run0 : Option (Grid 12) := box23068_13_gram137_run0Rows.map Grid.ofRows
private theorem box23068_13_gram137_run0_eq : (box23068_13_gram121_right.bind (run row23068Orientation.signs 3 0x81b5ba81b781)) = box23068_13_gram137_run0 := by decide +kernel

private theorem box23068_13_gram137_run : box23068_13_gram121_right.bind (run row23068Orientation.signs 3 0x81b5ba81b781) = box23068_13_gram137_run0 :=
  box23068_13_gram137_run0_eq

private def box23068_13_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram137_run0 0 0 0 5 (198219202072288) false).map Grid.toRows)
private def box23068_13_gram137_left : Option (Grid 12) := box23068_13_gram137_leftRows.map Grid.ofRows
private theorem box23068_13_gram137_left_eq : splitChild? row23068Orientation.signs box23068_13_gram137_run0 0 0 0 5 (198219202072288) false = box23068_13_gram137_left := by decide +kernel

private def box23068_13_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram137_run0 0 0 0 5 (198219202072288) true).map Grid.toRows)
private def box23068_13_gram137_right : Option (Grid 12) := box23068_13_gram137_rightRows.map Grid.ofRows
private theorem box23068_13_gram137_right_eq : splitChild? row23068Orientation.signs box23068_13_gram137_run0 0 0 0 5 (198219202072288) true = box23068_13_gram137_right := by decide +kernel

private def box23068_13_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram137_left.bind (run row23068Orientation.signs 9 0x6052753271327460321065b2b25121505310))).map Grid.toRows)
private def box23068_13_gram138_run0 : Option (Grid 12) := box23068_13_gram138_run0Rows.map Grid.ofRows
private theorem box23068_13_gram138_run0_eq : (box23068_13_gram137_left.bind (run row23068Orientation.signs 9 0x6052753271327460321065b2b25121505310)) = box23068_13_gram138_run0 := by decide +kernel

private theorem box23068_13_gram138_run : box23068_13_gram137_left.bind (run row23068Orientation.signs 9 0x6052753271327460321065b2b25121505310) = box23068_13_gram138_run0 :=
  box23068_13_gram138_run0_eq

private def box23068_13_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram138_run0 0 0 1 11 (104302679118578) false).map Grid.toRows)
private def box23068_13_gram138_left : Option (Grid 12) := box23068_13_gram138_leftRows.map Grid.ofRows
private theorem box23068_13_gram138_left_eq : splitChild? row23068Orientation.signs box23068_13_gram138_run0 0 0 1 11 (104302679118578) false = box23068_13_gram138_left := by decide +kernel

private def box23068_13_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram138_run0 0 0 1 11 (104302679118578) true).map Grid.toRows)
private def box23068_13_gram138_right : Option (Grid 12) := box23068_13_gram138_rightRows.map Grid.ofRows
private theorem box23068_13_gram138_right_eq : splitChild? row23068Orientation.signs box23068_13_gram138_run0 0 0 1 11 (104302679118578) true = box23068_13_gram138_right := by decide +kernel

private def box23068_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram138_left.bind (run row23068Orientation.signs 10 0xa18454b1b460406191b061b0b96061b585b1b051))).map Grid.toRows)
private def box23068_13_gram139_run0 : Option (Grid 12) := box23068_13_gram139_run0Rows.map Grid.ofRows
private theorem box23068_13_gram139_run0_eq : (box23068_13_gram138_left.bind (run row23068Orientation.signs 10 0xa18454b1b460406191b061b0b96061b585b1b051)) = box23068_13_gram139_run0 := by decide +kernel

private theorem box23068_13_gram139_run : box23068_13_gram138_left.bind (run row23068Orientation.signs 10 0xa18454b1b460406191b061b0b96061b585b1b051) = box23068_13_gram139_run0 :=
  box23068_13_gram139_run0_eq

private def box23068_13_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram139_run0 0 0 0 5 (192848810190645) false).map Grid.toRows)
private def box23068_13_gram139_left : Option (Grid 12) := box23068_13_gram139_leftRows.map Grid.ofRows
private theorem box23068_13_gram139_left_eq : splitChild? row23068Orientation.signs box23068_13_gram139_run0 0 0 0 5 (192848810190645) false = box23068_13_gram139_left := by decide +kernel

private def box23068_13_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram139_run0 0 0 0 5 (192848810190645) true).map Grid.toRows)
private def box23068_13_gram139_right : Option (Grid 12) := box23068_13_gram139_rightRows.map Grid.ofRows
private theorem box23068_13_gram139_right_eq : splitChild? row23068Orientation.signs box23068_13_gram139_run0 0 0 0 5 (192848810190645) true = box23068_13_gram139_right := by decide +kernel

private def box23068_13_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram139_left.bind (run row23068Orientation.signs 32 0xa753a5434372a34275327432a5b154b1a2b1ba81a581423173214321b460a3b843757194a1745473a2734273745375325432ba71b75143514051b7417321432142977194a184745375325432713254b142b19231432191b0b960b46084303210a3b84297b75374536052b3514351b251b0519231325021505310))).map Grid.toRows)
private def box23068_13_gram140_run0 : Option (Grid 12) := box23068_13_gram140_run0Rows.map Grid.ofRows
private theorem box23068_13_gram140_run0_eq : (box23068_13_gram139_left.bind (run row23068Orientation.signs 32 0xa753a5434372a34275327432a5b154b1a2b1ba81a581423173214321b460a3b843757194a1745473a2734273745375325432ba71b75143514051b7417321432142977194a184745375325432713254b142b19231432191b0b960b46084303210a3b84297b75374536052b3514351b251b0519231325021505310)) = box23068_13_gram140_run0 := by decide +kernel

private def box23068_13_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram140_run0.bind (run row23068Orientation.signs 29 0xa753a5434372a34275327432a5b154b1a2b1ba81a581423173214321b460a3b843757194a1745473a2734273745375325432ba71b75143514051))).map Grid.toRows)
private def box23068_13_gram140_run32 : Option (Grid 12) := box23068_13_gram140_run32Rows.map Grid.ofRows
private theorem box23068_13_gram140_run32_eq : (box23068_13_gram140_run0.bind (run row23068Orientation.signs 29 0xa753a5434372a34275327432a5b154b1a2b1ba81a581423173214321b460a3b843757194a1745473a2734273745375325432ba71b75143514051)) = box23068_13_gram140_run32 := by decide +kernel

private theorem box23068_13_gram140_run : box23068_13_gram139_left.bind (run row23068Orientation.signs 61 0xa753a5434372a34275327432a5b154b1a2b1ba81a581423173214321b460a3b843757194a1745473a2734273745375325432ba71b75143514051b7417321432142977194a184745375325432713254b142b19231432191b0b960b46084303210a3b84297b75374536052b3514351b251b0519231325021505310) = box23068_13_gram140_run32 :=
  run_from_eq row23068Orientation.signs 32 29 0xa753a5434372a34275327432a5b154b1a2b1ba81a581423173214321b460a3b843757194a1745473a2734273745375325432ba71b75143514051b7417321432142977194a184745375325432713254b142b19231432191b0b960b46084303210a3b84297b75374536052b3514351b251b0519231325021505310 box23068_13_gram140_run0_eq (box23068_13_gram140_run32_eq)

def box23068_13_gram140 : Tree 12 := .close 61 0xa753a5434372a34275327432a5b154b1a2b1ba81a581423173214321b460a3b843757194a1745473a2734273745375325432ba71b75143514051b7417321432142977194a184745375325432713254b142b19231432191b0b960b46084303210a3b84297b75374536052b3514351b251b0519231325021505310
private theorem box23068_13_gram140_checked : box23068_13_gram140.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram139_left = true :=
  Tree.checkToFrom_close_eq box23068_13_gram140_run (by decide +kernel)

private def box23068_13_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram139_right.bind (run row23068Orientation.signs 32 0xb18585a4a57354737532843242b173214321a3b8719442737453825375325432ba71b751b74173214321321042977194b753745375327132b3514351b2519231325021505310))).map Grid.toRows)
private def box23068_13_gram141_run0 : Option (Grid 12) := box23068_13_gram141_run0Rows.map Grid.ofRows
private theorem box23068_13_gram141_run0_eq : (box23068_13_gram139_right.bind (run row23068Orientation.signs 32 0xb18585a4a57354737532843242b173214321a3b8719442737453825375325432ba71b751b74173214321321042977194b753745375327132b3514351b2519231325021505310)) = box23068_13_gram141_run0 := by decide +kernel

private def box23068_13_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram141_run0.bind (run row23068Orientation.signs 3 0xb18585a4a573))).map Grid.toRows)
private def box23068_13_gram141_run32 : Option (Grid 12) := box23068_13_gram141_run32Rows.map Grid.ofRows
private theorem box23068_13_gram141_run32_eq : (box23068_13_gram141_run0.bind (run row23068Orientation.signs 3 0xb18585a4a573)) = box23068_13_gram141_run32 := by decide +kernel

private theorem box23068_13_gram141_run : box23068_13_gram139_right.bind (run row23068Orientation.signs 35 0xb18585a4a57354737532843242b173214321a3b8719442737453825375325432ba71b751b74173214321321042977194b753745375327132b3514351b2519231325021505310) = box23068_13_gram141_run32 :=
  run_from_eq row23068Orientation.signs 32 3 0xb18585a4a57354737532843242b173214321a3b8719442737453825375325432ba71b751b74173214321321042977194b753745375327132b3514351b2519231325021505310 box23068_13_gram141_run0_eq (box23068_13_gram141_run32_eq)

def box23068_13_gram141 : Tree 12 := .close 35 0xb18585a4a57354737532843242b173214321a3b8719442737453825375325432ba71b751b74173214321321042977194b753745375327132b3514351b2519231325021505310
private theorem box23068_13_gram141_checked : box23068_13_gram141.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram139_right = true :=
  Tree.checkToFrom_close_eq box23068_13_gram141_run (by decide +kernel)

def box23068_13_gram139 : Tree 12 := .split 10 0xa18454b1b460406191b061b0b96061b585b1b051 0 5 (192848810190645) box23068_13_gram140 box23068_13_gram141
private theorem box23068_13_gram139_checked : box23068_13_gram139.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram138_left = true :=
  Tree.checkToFrom_split_eq box23068_13_gram139_run box23068_13_gram139_left_eq box23068_13_gram139_right_eq box23068_13_gram140_checked box23068_13_gram141_checked

private def box23068_13_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram138_right.bind (run row23068Orientation.signs 32 0x719474b1b781b751719474b154b1b781b751719474b1b781b7518451b4607194a184605265b174b154b1b7814061b75161b0b4607194605265b174b14061b751719474b1b7817194875385b191b061b0b960b46081b561b5b753b351b051))).map Grid.toRows)
private def box23068_13_gram142_run0 : Option (Grid 12) := box23068_13_gram142_run0Rows.map Grid.ofRows
private theorem box23068_13_gram142_run0_eq : (box23068_13_gram138_right.bind (run row23068Orientation.signs 32 0x719474b1b781b751719474b154b1b781b751719474b1b781b7518451b4607194a184605265b174b154b1b7814061b75161b0b4607194605265b174b14061b751719474b1b7817194875385b191b061b0b960b46081b561b5b753b351b051)) = box23068_13_gram142_run0 := by decide +kernel

private def box23068_13_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram142_run0.bind (run row23068Orientation.signs 15 0x719474b1b781b751719474b154b1b781b751719474b1b781b7518451b460))).map Grid.toRows)
private def box23068_13_gram142_run32 : Option (Grid 12) := box23068_13_gram142_run32Rows.map Grid.ofRows
private theorem box23068_13_gram142_run32_eq : (box23068_13_gram142_run0.bind (run row23068Orientation.signs 15 0x719474b1b781b751719474b154b1b781b751719474b1b781b7518451b460)) = box23068_13_gram142_run32 := by decide +kernel

private theorem box23068_13_gram142_run : box23068_13_gram138_right.bind (run row23068Orientation.signs 47 0x719474b1b781b751719474b154b1b781b751719474b1b781b7518451b4607194a184605265b174b154b1b7814061b75161b0b4607194605265b174b14061b751719474b1b7817194875385b191b061b0b960b46081b561b5b753b351b051) = box23068_13_gram142_run32 :=
  run_from_eq row23068Orientation.signs 32 15 0x719474b1b781b751719474b154b1b781b751719474b1b781b7518451b4607194a184605265b174b154b1b7814061b75161b0b4607194605265b174b14061b751719474b1b7817194875385b191b061b0b960b46081b561b5b753b351b051 box23068_13_gram142_run0_eq (box23068_13_gram142_run32_eq)

private def box23068_13_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram142_run32 0 0 0 5 (192848810190645) false).map Grid.toRows)
private def box23068_13_gram142_left : Option (Grid 12) := box23068_13_gram142_leftRows.map Grid.ofRows
private theorem box23068_13_gram142_left_eq : splitChild? row23068Orientation.signs box23068_13_gram142_run32 0 0 0 5 (192848810190645) false = box23068_13_gram142_left := by decide +kernel

private def box23068_13_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram142_run32 0 0 0 5 (192848810190645) true).map Grid.toRows)
private def box23068_13_gram142_right : Option (Grid 12) := box23068_13_gram142_rightRows.map Grid.ofRows
private theorem box23068_13_gram142_right_eq : splitChild? row23068Orientation.signs box23068_13_gram142_run32 0 0 0 5 (192848810190645) true = box23068_13_gram142_right := by decide +kernel

private def box23068_13_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram142_left.bind (run row23068Orientation.signs 32 0x80438472437287b184b174b187a1b471b751b7414231b46043757194a1745473427374538253605275325432713254b142b1432191b0b960b460321042977194a18465b2605274b1b781b7514351b251b0519231325021505310))).map Grid.toRows)
private def box23068_13_gram143_run0 : Option (Grid 12) := box23068_13_gram143_run0Rows.map Grid.ofRows
private theorem box23068_13_gram143_run0_eq : (box23068_13_gram142_left.bind (run row23068Orientation.signs 32 0x80438472437287b184b174b187a1b471b751b7414231b46043757194a1745473427374538253605275325432713254b142b1432191b0b960b460321042977194a18465b2605274b1b781b7514351b251b0519231325021505310)) = box23068_13_gram143_run0 := by decide +kernel

private def box23068_13_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram143_run0.bind (run row23068Orientation.signs 13 0x80438472437287b184b174b187a1b471b751b7414231b4604375))).map Grid.toRows)
private def box23068_13_gram143_run32 : Option (Grid 12) := box23068_13_gram143_run32Rows.map Grid.ofRows
private theorem box23068_13_gram143_run32_eq : (box23068_13_gram143_run0.bind (run row23068Orientation.signs 13 0x80438472437287b184b174b187a1b471b751b7414231b4604375)) = box23068_13_gram143_run32 := by decide +kernel

private theorem box23068_13_gram143_run : box23068_13_gram142_left.bind (run row23068Orientation.signs 45 0x80438472437287b184b174b187a1b471b751b7414231b46043757194a1745473427374538253605275325432713254b142b1432191b0b960b460321042977194a18465b2605274b1b781b7514351b251b0519231325021505310) = box23068_13_gram143_run32 :=
  run_from_eq row23068Orientation.signs 32 13 0x80438472437287b184b174b187a1b471b751b7414231b46043757194a1745473427374538253605275325432713254b142b1432191b0b960b460321042977194a18465b2605274b1b781b7514351b251b0519231325021505310 box23068_13_gram143_run0_eq (box23068_13_gram143_run32_eq)

def box23068_13_gram143 : Tree 12 := .close 45 0x80438472437287b184b174b187a1b471b751b7414231b46043757194a1745473427374538253605275325432713254b142b1432191b0b960b460321042977194a18465b2605274b1b781b7514351b251b0519231325021505310
private theorem box23068_13_gram143_checked : box23068_13_gram143.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram142_left = true :=
  Tree.checkToFrom_close_eq box23068_13_gram143_run (by decide +kernel)

private def box23068_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram142_right.bind (run row23068Orientation.signs 25 0x732171a8a174875374537532713254b1b4714371b751b7417321b46032107194745360527532713243517321325021505310))).map Grid.toRows)
private def box23068_13_gram144_run0 : Option (Grid 12) := box23068_13_gram144_run0Rows.map Grid.ofRows
private theorem box23068_13_gram144_run0_eq : (box23068_13_gram142_right.bind (run row23068Orientation.signs 25 0x732171a8a174875374537532713254b1b4714371b751b7417321b46032107194745360527532713243517321325021505310)) = box23068_13_gram144_run0 := by decide +kernel

private theorem box23068_13_gram144_run : box23068_13_gram142_right.bind (run row23068Orientation.signs 25 0x732171a8a174875374537532713254b1b4714371b751b7417321b46032107194745360527532713243517321325021505310) = box23068_13_gram144_run0 :=
  box23068_13_gram144_run0_eq

def box23068_13_gram144 : Tree 12 := .close 25 0x732171a8a174875374537532713254b1b4714371b751b7417321b46032107194745360527532713243517321325021505310
private theorem box23068_13_gram144_checked : box23068_13_gram144.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram142_right = true :=
  Tree.checkToFrom_close_eq box23068_13_gram144_run (by decide +kernel)

def box23068_13_gram142 : Tree 12 := .split 47 0x719474b1b781b751719474b154b1b781b751719474b1b781b7518451b4607194a184605265b174b154b1b7814061b75161b0b4607194605265b174b14061b751719474b1b7817194875385b191b061b0b960b46081b561b5b753b351b051 0 5 (192848810190645) box23068_13_gram143 box23068_13_gram144
private theorem box23068_13_gram142_checked : box23068_13_gram142.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram138_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram142_run box23068_13_gram142_left_eq box23068_13_gram142_right_eq box23068_13_gram143_checked box23068_13_gram144_checked

def box23068_13_gram138 : Tree 12 := .split 9 0x6052753271327460321065b2b25121505310 1 11 (104302679118578) box23068_13_gram139 box23068_13_gram142
private theorem box23068_13_gram138_checked : box23068_13_gram138.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram137_left = true :=
  Tree.checkToFrom_split_eq box23068_13_gram138_run box23068_13_gram138_left_eq box23068_13_gram138_right_eq box23068_13_gram139_checked box23068_13_gram142_checked

private def box23068_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram137_right.bind (run row23068Orientation.signs 19 0x7532713232107453215332102153b732753254b1b251b46032102153b351b051325021505310))).map Grid.toRows)
private def box23068_13_gram145_run0 : Option (Grid 12) := box23068_13_gram145_run0Rows.map Grid.ofRows
private theorem box23068_13_gram145_run0_eq : (box23068_13_gram137_right.bind (run row23068Orientation.signs 19 0x7532713232107453215332102153b732753254b1b251b46032102153b351b051325021505310)) = box23068_13_gram145_run0 := by decide +kernel

private theorem box23068_13_gram145_run : box23068_13_gram137_right.bind (run row23068Orientation.signs 19 0x7532713232107453215332102153b732753254b1b251b46032102153b351b051325021505310) = box23068_13_gram145_run0 :=
  box23068_13_gram145_run0_eq

private def box23068_13_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram145_run0 0 0 1 11 (104302679118578) false).map Grid.toRows)
private def box23068_13_gram145_left : Option (Grid 12) := box23068_13_gram145_leftRows.map Grid.ofRows
private theorem box23068_13_gram145_left_eq : splitChild? row23068Orientation.signs box23068_13_gram145_run0 0 0 1 11 (104302679118578) false = box23068_13_gram145_left := by decide +kernel

private def box23068_13_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram145_run0 0 0 1 11 (104302679118578) true).map Grid.toRows)
private def box23068_13_gram145_right : Option (Grid 12) := box23068_13_gram145_rightRows.map Grid.ofRows
private theorem box23068_13_gram145_right_eq : splitChild? row23068Orientation.signs box23068_13_gram145_run0 0 0 1 11 (104302679118578) true = box23068_13_gram145_right := by decide +kernel

private def box23068_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram145_left.bind (run row23068Orientation.signs 24 0x7194a18474b154b1b751b460719474b140b1b751b4607194745354b140b1435191b0b960b460b75385b154b1b351b051))).map Grid.toRows)
private def box23068_13_gram146_run0 : Option (Grid 12) := box23068_13_gram146_run0Rows.map Grid.ofRows
private theorem box23068_13_gram146_run0_eq : (box23068_13_gram145_left.bind (run row23068Orientation.signs 24 0x7194a18474b154b1b751b460719474b140b1b751b4607194745354b140b1435191b0b960b460b75385b154b1b351b051)) = box23068_13_gram146_run0 := by decide +kernel

private theorem box23068_13_gram146_run : box23068_13_gram145_left.bind (run row23068Orientation.signs 24 0x7194a18474b154b1b751b460719474b140b1b751b4607194745354b140b1435191b0b960b460b75385b154b1b351b051) = box23068_13_gram146_run0 :=
  box23068_13_gram146_run0_eq

private def box23068_13_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram146_run0 0 0 0 5 (203589593953930) false).map Grid.toRows)
private def box23068_13_gram146_left : Option (Grid 12) := box23068_13_gram146_leftRows.map Grid.ofRows
private theorem box23068_13_gram146_left_eq : splitChild? row23068Orientation.signs box23068_13_gram146_run0 0 0 0 5 (203589593953930) false = box23068_13_gram146_left := by decide +kernel

private def box23068_13_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram146_run0 0 0 0 5 (203589593953930) true).map Grid.toRows)
private def box23068_13_gram146_right : Option (Grid 12) := box23068_13_gram146_rightRows.map Grid.ofRows
private theorem box23068_13_gram146_right_eq : splitChild? row23068Orientation.signs box23068_13_gram146_run0 0 0 0 5 (203589593953930) true = box23068_13_gram146_right := by decide +kernel

private def box23068_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram146_left.bind (run row23068Orientation.signs 32 0xa753a54343a2a382a3427532a5b154b182a1a581a281ba715471a27132714251542173214321b4607194a174a27342737453825375325432713254b142b14051543173214321b4603210a3b8429771947453753240b14351b251b05192317321325021505310))).map Grid.toRows)
private def box23068_13_gram147_run0 : Option (Grid 12) := box23068_13_gram147_run0Rows.map Grid.ofRows
private theorem box23068_13_gram147_run0_eq : (box23068_13_gram146_left.bind (run row23068Orientation.signs 32 0xa753a54343a2a382a3427532a5b154b182a1a581a281ba715471a27132714251542173214321b4607194a174a27342737453825375325432713254b142b14051543173214321b4603210a3b8429771947453753240b14351b251b05192317321325021505310)) = box23068_13_gram147_run0 := by decide +kernel

private def box23068_13_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram147_run0.bind (run row23068Orientation.signs 19 0xa753a54343a2a382a3427532a5b154b182a1a581a281ba715471a27132714251542173214321))).map Grid.toRows)
private def box23068_13_gram147_run32 : Option (Grid 12) := box23068_13_gram147_run32Rows.map Grid.ofRows
private theorem box23068_13_gram147_run32_eq : (box23068_13_gram147_run0.bind (run row23068Orientation.signs 19 0xa753a54343a2a382a3427532a5b154b182a1a581a281ba715471a27132714251542173214321)) = box23068_13_gram147_run32 := by decide +kernel

private theorem box23068_13_gram147_run : box23068_13_gram146_left.bind (run row23068Orientation.signs 51 0xa753a54343a2a382a3427532a5b154b182a1a581a281ba715471a27132714251542173214321b4607194a174a27342737453825375325432713254b142b14051543173214321b4603210a3b8429771947453753240b14351b251b05192317321325021505310) = box23068_13_gram147_run32 :=
  run_from_eq row23068Orientation.signs 32 19 0xa753a54343a2a382a3427532a5b154b182a1a581a281ba715471a27132714251542173214321b4607194a174a27342737453825375325432713254b142b14051543173214321b4603210a3b8429771947453753240b14351b251b05192317321325021505310 box23068_13_gram147_run0_eq (box23068_13_gram147_run32_eq)

def box23068_13_gram147 : Tree 12 := .close 51 0xa753a54343a2a382a3427532a5b154b182a1a581a281ba715471a27132714251542173214321b4607194a174a27342737453825375325432713254b142b14051543173214321b4603210a3b8429771947453753240b14351b251b05192317321325021505310
private theorem box23068_13_gram147_checked : box23068_13_gram147.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram146_left = true :=
  Tree.checkToFrom_close_eq box23068_13_gram147_run (by decide +kernel)

private def box23068_13_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram146_right.bind (run row23068Orientation.signs 17 0x71a8a174875374537532713243717321719474537532713243517321325021505310))).map Grid.toRows)
private def box23068_13_gram148_run0 : Option (Grid 12) := box23068_13_gram148_run0Rows.map Grid.ofRows
private theorem box23068_13_gram148_run0_eq : (box23068_13_gram146_right.bind (run row23068Orientation.signs 17 0x71a8a174875374537532713243717321719474537532713243517321325021505310)) = box23068_13_gram148_run0 := by decide +kernel

private theorem box23068_13_gram148_run : box23068_13_gram146_right.bind (run row23068Orientation.signs 17 0x71a8a174875374537532713243717321719474537532713243517321325021505310) = box23068_13_gram148_run0 :=
  box23068_13_gram148_run0_eq

def box23068_13_gram148 : Tree 12 := .close 17 0x71a8a174875374537532713243717321719474537532713243517321325021505310
private theorem box23068_13_gram148_checked : box23068_13_gram148.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram146_right = true :=
  Tree.checkToFrom_close_eq box23068_13_gram148_run (by decide +kernel)

def box23068_13_gram146 : Tree 12 := .split 24 0x7194a18474b154b1b751b460719474b140b1b751b4607194745354b140b1435191b0b960b460b75385b154b1b351b051 0 5 (203589593953930) box23068_13_gram147 box23068_13_gram148
private theorem box23068_13_gram146_checked : box23068_13_gram146.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram145_left = true :=
  Tree.checkToFrom_split_eq box23068_13_gram146_run box23068_13_gram146_left_eq box23068_13_gram146_right_eq box23068_13_gram147_checked box23068_13_gram148_checked

private def box23068_13_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram145_right.bind (run row23068Orientation.signs 32 0xa3b84297719474b1b781b751719474b1b781b751719474b1b781b7514351719474b154b1b781b751b460719474b140b1b781b751b460719474b140b1b781b7517194a18474b1b460719474b140b1719485b1923191b0b960b46081b5b7538753b351b051))).map Grid.toRows)
private def box23068_13_gram149_run0 : Option (Grid 12) := box23068_13_gram149_run0Rows.map Grid.ofRows
private theorem box23068_13_gram149_run0_eq : (box23068_13_gram145_right.bind (run row23068Orientation.signs 32 0xa3b84297719474b1b781b751719474b1b781b751719474b1b781b7514351719474b154b1b781b751b460719474b140b1b781b751b460719474b140b1b781b7517194a18474b1b460719474b140b1719485b1923191b0b960b46081b5b7538753b351b051)) = box23068_13_gram149_run0 := by decide +kernel

private def box23068_13_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram149_run0.bind (run row23068Orientation.signs 18 0xa3b84297719474b1b781b751719474b1b781b751719474b1b781b7514351719474b154b1))).map Grid.toRows)
private def box23068_13_gram149_run32 : Option (Grid 12) := box23068_13_gram149_run32Rows.map Grid.ofRows
private theorem box23068_13_gram149_run32_eq : (box23068_13_gram149_run0.bind (run row23068Orientation.signs 18 0xa3b84297719474b1b781b751719474b1b781b751719474b1b781b7514351719474b154b1)) = box23068_13_gram149_run32 := by decide +kernel

private theorem box23068_13_gram149_run : box23068_13_gram145_right.bind (run row23068Orientation.signs 50 0xa3b84297719474b1b781b751719474b1b781b751719474b1b781b7514351719474b154b1b781b751b460719474b140b1b781b751b460719474b140b1b781b7517194a18474b1b460719474b140b1719485b1923191b0b960b46081b5b7538753b351b051) = box23068_13_gram149_run32 :=
  run_from_eq row23068Orientation.signs 32 18 0xa3b84297719474b1b781b751719474b1b781b751719474b1b781b7514351719474b154b1b781b751b460719474b140b1b781b751b460719474b140b1b781b7517194a18474b1b460719474b140b1719485b1923191b0b960b46081b5b7538753b351b051 box23068_13_gram149_run0_eq (box23068_13_gram149_run32_eq)

private def box23068_13_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram149_run32 0 0 0 5 (203589593953930) false).map Grid.toRows)
private def box23068_13_gram149_left : Option (Grid 12) := box23068_13_gram149_leftRows.map Grid.ofRows
private theorem box23068_13_gram149_left_eq : splitChild? row23068Orientation.signs box23068_13_gram149_run32 0 0 0 5 (203589593953930) false = box23068_13_gram149_left := by decide +kernel

private def box23068_13_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram149_run32 0 0 0 5 (203589593953930) true).map Grid.toRows)
private def box23068_13_gram149_right : Option (Grid 12) := box23068_13_gram149_rightRows.map Grid.ofRows
private theorem box23068_13_gram149_right_eq : splitChild? row23068Orientation.signs box23068_13_gram149_run32 0 0 0 5 (203589593953930) true = box23068_13_gram149_right := by decide +kernel

private def box23068_13_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram149_left.bind (run row23068Orientation.signs 20 0x71a8a174875374537532713254b1b4714371b7517321321071947453753271327321325021505310))).map Grid.toRows)
private def box23068_13_gram150_run0 : Option (Grid 12) := box23068_13_gram150_run0Rows.map Grid.ofRows
private theorem box23068_13_gram150_run0_eq : (box23068_13_gram149_left.bind (run row23068Orientation.signs 20 0x71a8a174875374537532713254b1b4714371b7517321321071947453753271327321325021505310)) = box23068_13_gram150_run0 := by decide +kernel

private theorem box23068_13_gram150_run : box23068_13_gram149_left.bind (run row23068Orientation.signs 20 0x71a8a174875374537532713254b1b4714371b7517321321071947453753271327321325021505310) = box23068_13_gram150_run0 :=
  box23068_13_gram150_run0_eq

def box23068_13_gram150 : Tree 12 := .close 20 0x71a8a174875374537532713254b1b4714371b7517321321071947453753271327321325021505310
private theorem box23068_13_gram150_checked : box23068_13_gram150.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram149_left = true :=
  Tree.checkToFrom_close_eq box23068_13_gram150_run (by decide +kernel)

private def box23068_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram149_right.bind (run row23068Orientation.signs 32 0xa253a54343a2a382a342a53254b182a1a28154714371a27132717451543173214321b46042977194a174a2739273745382537532713240b1b0519231423173214321325021505310))).map Grid.toRows)
private def box23068_13_gram151_run0 : Option (Grid 12) := box23068_13_gram151_run0Rows.map Grid.ofRows
private theorem box23068_13_gram151_run0_eq : (box23068_13_gram149_right.bind (run row23068Orientation.signs 32 0xa253a54343a2a382a342a53254b182a1a28154714371a27132717451543173214321b46042977194a174a2739273745382537532713240b1b0519231423173214321325021505310)) = box23068_13_gram151_run0 := by decide +kernel

private def box23068_13_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram151_run0.bind (run row23068Orientation.signs 4 0xa253a54343a2a382))).map Grid.toRows)
private def box23068_13_gram151_run32 : Option (Grid 12) := box23068_13_gram151_run32Rows.map Grid.ofRows
private theorem box23068_13_gram151_run32_eq : (box23068_13_gram151_run0.bind (run row23068Orientation.signs 4 0xa253a54343a2a382)) = box23068_13_gram151_run32 := by decide +kernel

private theorem box23068_13_gram151_run : box23068_13_gram149_right.bind (run row23068Orientation.signs 36 0xa253a54343a2a382a342a53254b182a1a28154714371a27132717451543173214321b46042977194a174a2739273745382537532713240b1b0519231423173214321325021505310) = box23068_13_gram151_run32 :=
  run_from_eq row23068Orientation.signs 32 4 0xa253a54343a2a382a342a53254b182a1a28154714371a27132717451543173214321b46042977194a174a2739273745382537532713240b1b0519231423173214321325021505310 box23068_13_gram151_run0_eq (box23068_13_gram151_run32_eq)

def box23068_13_gram151 : Tree 12 := .close 36 0xa253a54343a2a382a342a53254b182a1a28154714371a27132717451543173214321b46042977194a174a2739273745382537532713240b1b0519231423173214321325021505310
private theorem box23068_13_gram151_checked : box23068_13_gram151.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram149_right = true :=
  Tree.checkToFrom_close_eq box23068_13_gram151_run (by decide +kernel)

def box23068_13_gram149 : Tree 12 := .split 50 0xa3b84297719474b1b781b751719474b1b781b751719474b1b781b7514351719474b154b1b781b751b460719474b140b1b781b751b460719474b140b1b781b7517194a18474b1b460719474b140b1719485b1923191b0b960b46081b5b7538753b351b051 0 5 (203589593953930) box23068_13_gram150 box23068_13_gram151
private theorem box23068_13_gram149_checked : box23068_13_gram149.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram145_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram149_run box23068_13_gram149_left_eq box23068_13_gram149_right_eq box23068_13_gram150_checked box23068_13_gram151_checked

def box23068_13_gram145 : Tree 12 := .split 19 0x7532713232107453215332102153b732753254b1b251b46032102153b351b051325021505310 1 11 (104302679118578) box23068_13_gram146 box23068_13_gram149
private theorem box23068_13_gram145_checked : box23068_13_gram145.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram137_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram145_run box23068_13_gram145_left_eq box23068_13_gram145_right_eq box23068_13_gram146_checked box23068_13_gram149_checked

def box23068_13_gram137 : Tree 12 := .split 3 0x81b5ba81b781 0 5 (198219202072288) box23068_13_gram138 box23068_13_gram145
theorem box23068_13_gram137_checked : box23068_13_gram137.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram121_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram137_run box23068_13_gram137_left_eq box23068_13_gram137_right_eq box23068_13_gram138_checked box23068_13_gram145_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
