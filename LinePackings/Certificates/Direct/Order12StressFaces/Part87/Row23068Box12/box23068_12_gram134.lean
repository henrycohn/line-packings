module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box12.Bounds

/-! # Gram checks for row 23068 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram80_right.bind (run row23068Orientation.signs 14 0x85b1b781b381b1857185875385b1b18585b1b251b18585b181b5b185))).map Grid.toRows)
private def box23068_12_gram134_run0 : Option (Grid 12) := box23068_12_gram134_run0Rows.map Grid.ofRows
private theorem box23068_12_gram134_run0_eq : (box23068_12_gram80_right.bind (run row23068Orientation.signs 14 0x85b1b781b381b1857185875385b1b18585b1b251b18585b181b5b185)) = box23068_12_gram134_run0 := by decide +kernel

private theorem box23068_12_gram134_run : box23068_12_gram80_right.bind (run row23068Orientation.signs 14 0x85b1b781b381b1857185875385b1b18585b1b251b18585b181b5b185) = box23068_12_gram134_run0 :=
  box23068_12_gram134_run0_eq

private def box23068_12_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram134_run0 0 0 0 5 (187108982374565) false).map Grid.toRows)
private def box23068_12_gram134_left : Option (Grid 12) := box23068_12_gram134_leftRows.map Grid.ofRows
private theorem box23068_12_gram134_left_eq : splitChild? row23068Orientation.signs box23068_12_gram134_run0 0 0 0 5 (187108982374565) false = box23068_12_gram134_left := by decide +kernel

private def box23068_12_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram134_run0 0 0 0 5 (187108982374565) true).map Grid.toRows)
private def box23068_12_gram134_right : Option (Grid 12) := box23068_12_gram134_rightRows.map Grid.ofRows
private theorem box23068_12_gram134_right_eq : splitChild? row23068Orientation.signs box23068_12_gram134_run0 0 0 0 5 (187108982374565) true = box23068_12_gram134_right := by decide +kernel

private def box23068_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram134_left.bind (run row23068Orientation.signs 3 0xb18585315310))).map Grid.toRows)
private def box23068_12_gram135_run0 : Option (Grid 12) := box23068_12_gram135_run0Rows.map Grid.ofRows
private theorem box23068_12_gram135_run0_eq : (box23068_12_gram134_left.bind (run row23068Orientation.signs 3 0xb18585315310)) = box23068_12_gram135_run0 := by decide +kernel

private theorem box23068_12_gram135_run : box23068_12_gram134_left.bind (run row23068Orientation.signs 3 0xb18585315310) = box23068_12_gram135_run0 :=
  box23068_12_gram135_run0_eq

def box23068_12_gram135 : Tree 12 := .close 3 0xb18585315310
private theorem box23068_12_gram135_checked : box23068_12_gram135.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram134_left = true :=
  Tree.checkToFrom_close_eq box23068_12_gram135_run (by decide +kernel)

private def box23068_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram134_right.bind (run row23068Orientation.signs 3 0xb253b3515310))).map Grid.toRows)
private def box23068_12_gram136_run0 : Option (Grid 12) := box23068_12_gram136_run0Rows.map Grid.ofRows
private theorem box23068_12_gram136_run0_eq : (box23068_12_gram134_right.bind (run row23068Orientation.signs 3 0xb253b3515310)) = box23068_12_gram136_run0 := by decide +kernel

private theorem box23068_12_gram136_run : box23068_12_gram134_right.bind (run row23068Orientation.signs 3 0xb253b3515310) = box23068_12_gram136_run0 :=
  box23068_12_gram136_run0_eq

private def box23068_12_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram136_run0 0 0 0 5 (197849766151602) false).map Grid.toRows)
private def box23068_12_gram136_left : Option (Grid 12) := box23068_12_gram136_leftRows.map Grid.ofRows
private theorem box23068_12_gram136_left_eq : splitChild? row23068Orientation.signs box23068_12_gram136_run0 0 0 0 5 (197849766151602) false = box23068_12_gram136_left := by decide +kernel

private def box23068_12_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram136_run0 0 0 0 5 (197849766151602) true).map Grid.toRows)
private def box23068_12_gram136_right : Option (Grid 12) := box23068_12_gram136_rightRows.map Grid.ofRows
private theorem box23068_12_gram136_right_eq : splitChild? row23068Orientation.signs box23068_12_gram136_run0 0 0 0 5 (197849766151602) true = box23068_12_gram136_right := by decide +kernel

private def box23068_12_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram136_left.bind (run row23068Orientation.signs 3 0x81b585315310))).map Grid.toRows)
private def box23068_12_gram137_run0 : Option (Grid 12) := box23068_12_gram137_run0Rows.map Grid.ofRows
private theorem box23068_12_gram137_run0_eq : (box23068_12_gram136_left.bind (run row23068Orientation.signs 3 0x81b585315310)) = box23068_12_gram137_run0 := by decide +kernel

private theorem box23068_12_gram137_run : box23068_12_gram136_left.bind (run row23068Orientation.signs 3 0x81b585315310) = box23068_12_gram137_run0 :=
  box23068_12_gram137_run0_eq

def box23068_12_gram137 : Tree 12 := .close 3 0x81b585315310
private theorem box23068_12_gram137_checked : box23068_12_gram137.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram136_left = true :=
  Tree.checkToFrom_close_eq box23068_12_gram137_run (by decide +kernel)

private def box23068_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram136_right.bind (run row23068Orientation.signs 32 0x719474b1b751719474b1719474b17532713232107194a1848753215365b28451321074532153753254b191b0b960b4603210b7532153b7327532b351b051325021505310))).map Grid.toRows)
private def box23068_12_gram138_run0 : Option (Grid 12) := box23068_12_gram138_run0Rows.map Grid.ofRows
private theorem box23068_12_gram138_run0_eq : (box23068_12_gram136_right.bind (run row23068Orientation.signs 32 0x719474b1b751719474b1719474b17532713232107194a1848753215365b28451321074532153753254b191b0b960b4603210b7532153b7327532b351b051325021505310)) = box23068_12_gram138_run0 := by decide +kernel

private def box23068_12_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram138_run0.bind (run row23068Orientation.signs 2 0x719474b1))).map Grid.toRows)
private def box23068_12_gram138_run32 : Option (Grid 12) := box23068_12_gram138_run32Rows.map Grid.ofRows
private theorem box23068_12_gram138_run32_eq : (box23068_12_gram138_run0.bind (run row23068Orientation.signs 2 0x719474b1)) = box23068_12_gram138_run32 := by decide +kernel

private theorem box23068_12_gram138_run : box23068_12_gram136_right.bind (run row23068Orientation.signs 34 0x719474b1b751719474b1719474b17532713232107194a1848753215365b28451321074532153753254b191b0b960b4603210b7532153b7327532b351b051325021505310) = box23068_12_gram138_run32 :=
  run_from_eq row23068Orientation.signs 32 2 0x719474b1b751719474b1719474b17532713232107194a1848753215365b28451321074532153753254b191b0b960b4603210b7532153b7327532b351b051325021505310 box23068_12_gram138_run0_eq (box23068_12_gram138_run32_eq)

private def box23068_12_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram138_run32 0 0 1 11 (119423624344809) false).map Grid.toRows)
private def box23068_12_gram138_left : Option (Grid 12) := box23068_12_gram138_leftRows.map Grid.ofRows
private theorem box23068_12_gram138_left_eq : splitChild? row23068Orientation.signs box23068_12_gram138_run32 0 0 1 11 (119423624344809) false = box23068_12_gram138_left := by decide +kernel

private def box23068_12_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram138_run32 0 0 1 11 (119423624344809) true).map Grid.toRows)
private def box23068_12_gram138_right : Option (Grid 12) := box23068_12_gram138_rightRows.map Grid.ofRows
private theorem box23068_12_gram138_right_eq : splitChild? row23068Orientation.signs box23068_12_gram138_run32 0 0 1 11 (119423624344809) true = box23068_12_gram138_right := by decide +kernel

private def box23068_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram138_left.bind (run row23068Orientation.signs 32 0x732171a8a17487537453753271324371732171a4a184845184a5a185a5735473a5814321a385a184a5734273a5814371432184a742a7a3857194a184a573a27374b1a581b751872184a7a3857194a184a57374b1b781a581b751872184a7a3857194a184a57374b1b781a581b7514351872184a7a3857194a184a57384b174b154b1b781a581b7518721b460a3b8719474b1b781ba714061b75161b0b46061b57194825385b174b1b781b751b351b05191b0))).map Grid.toRows)
private def box23068_12_gram139_run0 : Option (Grid 12) := box23068_12_gram139_run0Rows.map Grid.ofRows
private theorem box23068_12_gram139_run0_eq : (box23068_12_gram138_left.bind (run row23068Orientation.signs 32 0x732171a8a17487537453753271324371732171a4a184845184a5a185a5735473a5814321a385a184a5734273a5814371432184a742a7a3857194a184a573a27374b1a581b751872184a7a3857194a184a57374b1b781a581b751872184a7a3857194a184a57374b1b781a581b7514351872184a7a3857194a184a57384b174b154b1b781a581b7518721b460a3b8719474b1b781ba714061b75161b0b46061b57194825385b174b1b781b751b351b05191b0)) = box23068_12_gram139_run0 := by decide +kernel

private def box23068_12_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram139_run0.bind (run row23068Orientation.signs 32 0x732171a8a17487537453753271324371732171a4a184845184a5a185a5735473a5814321a385a184a5734273a5814371432184a742a7a3857194a184a573a27374b1a581b751872184a7a3857194a184a57374b1b781a581b751872184a7a3857194a184a57374b1b781a581b75143518721))).map Grid.toRows)
private def box23068_12_gram139_run32 : Option (Grid 12) := box23068_12_gram139_run32Rows.map Grid.ofRows
private theorem box23068_12_gram139_run32_eq : (box23068_12_gram139_run0.bind (run row23068Orientation.signs 32 0x732171a8a17487537453753271324371732171a4a184845184a5a185a5735473a5814321a385a184a5734273a5814371432184a742a7a3857194a184a573a27374b1a581b751872184a7a3857194a184a57374b1b781a581b751872184a7a3857194a184a57374b1b781a581b75143518721)) = box23068_12_gram139_run32 := by decide +kernel

private def box23068_12_gram139_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram139_run32.bind (run row23068Orientation.signs 25 0x732171a8a17487537453753271324371732171a4a184845184a5a185a5735473a5814321a385a184a5734273a58143714321))).map Grid.toRows)
private def box23068_12_gram139_run64 : Option (Grid 12) := box23068_12_gram139_run64Rows.map Grid.ofRows
private theorem box23068_12_gram139_run64_eq : (box23068_12_gram139_run32.bind (run row23068Orientation.signs 25 0x732171a8a17487537453753271324371732171a4a184845184a5a185a5735473a5814321a385a184a5734273a58143714321)) = box23068_12_gram139_run64 := by decide +kernel

private theorem box23068_12_gram139_run : box23068_12_gram138_left.bind (run row23068Orientation.signs 89 0x732171a8a17487537453753271324371732171a4a184845184a5a185a5735473a5814321a385a184a5734273a5814371432184a742a7a3857194a184a573a27374b1a581b751872184a7a3857194a184a57374b1b781a581b751872184a7a3857194a184a57374b1b781a581b7514351872184a7a3857194a184a57384b174b154b1b781a581b7518721b460a3b8719474b1b781ba714061b75161b0b46061b57194825385b174b1b781b751b351b05191b0) = box23068_12_gram139_run64 :=
  run_from_eq row23068Orientation.signs 32 57 0x732171a8a17487537453753271324371732171a4a184845184a5a185a5735473a5814321a385a184a5734273a5814371432184a742a7a3857194a184a573a27374b1a581b751872184a7a3857194a184a57374b1b781a581b751872184a7a3857194a184a57374b1b781a581b7514351872184a7a3857194a184a57384b174b154b1b781a581b7518721b460a3b8719474b1b781ba714061b75161b0b46061b57194825385b174b1b781b751b351b05191b0 box23068_12_gram139_run0_eq (run_from_eq row23068Orientation.signs 32 25 0x732171a8a17487537453753271324371732171a4a184845184a5a185a5735473a5814321a385a184a5734273a5814371432184a742a7a3857194a184a573a27374b1a581b751872184a7a3857194a184a57374b1b781a581b751872184a7a3857194a184a57374b1b781a581b75143518721 box23068_12_gram139_run32_eq (box23068_12_gram139_run64_eq))

def box23068_12_gram139 : Tree 12 := .close 89 0x732171a8a17487537453753271324371732171a4a184845184a5a185a5735473a5814321a385a184a5734273a5814371432184a742a7a3857194a184a573a27374b1a581b751872184a7a3857194a184a57374b1b781a581b751872184a7a3857194a184a57374b1b781a581b7514351872184a7a3857194a184a57384b174b154b1b781a581b7518721b460a3b8719474b1b781ba714061b75161b0b46061b57194825385b174b1b781b751b351b05191b0
private theorem box23068_12_gram139_checked : box23068_12_gram139.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram138_left = true :=
  Tree.checkToFrom_close_eq box23068_12_gram139_run (by decide +kernel)

private def box23068_12_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram138_right.bind (run row23068Orientation.signs 3 0x853181b585b1))).map Grid.toRows)
private def box23068_12_gram140_run0 : Option (Grid 12) := box23068_12_gram140_run0Rows.map Grid.ofRows
private theorem box23068_12_gram140_run0_eq : (box23068_12_gram138_right.bind (run row23068Orientation.signs 3 0x853181b585b1)) = box23068_12_gram140_run0 := by decide +kernel

private theorem box23068_12_gram140_run : box23068_12_gram138_right.bind (run row23068Orientation.signs 3 0x853181b585b1) = box23068_12_gram140_run0 :=
  box23068_12_gram140_run0_eq

def box23068_12_gram140 : Tree 12 := .close 3 0x853181b585b1
private theorem box23068_12_gram140_checked : box23068_12_gram140.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram138_right = true :=
  Tree.checkToFrom_close_eq box23068_12_gram140_run (by decide +kernel)

def box23068_12_gram138 : Tree 12 := .split 34 0x719474b1b751719474b1719474b17532713232107194a1848753215365b28451321074532153753254b191b0b960b4603210b7532153b7327532b351b051325021505310 1 11 (119423624344809) box23068_12_gram139 box23068_12_gram140
private theorem box23068_12_gram138_checked : box23068_12_gram138.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram136_right = true :=
  Tree.checkToFrom_split_eq box23068_12_gram138_run box23068_12_gram138_left_eq box23068_12_gram138_right_eq box23068_12_gram139_checked box23068_12_gram140_checked

def box23068_12_gram136 : Tree 12 := .split 3 0xb253b3515310 0 5 (197849766151602) box23068_12_gram137 box23068_12_gram138
private theorem box23068_12_gram136_checked : box23068_12_gram136.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram134_right = true :=
  Tree.checkToFrom_split_eq box23068_12_gram136_run box23068_12_gram136_left_eq box23068_12_gram136_right_eq box23068_12_gram137_checked box23068_12_gram138_checked

def box23068_12_gram134 : Tree 12 := .split 14 0x85b1b781b381b1857185875385b1b18585b1b251b18585b181b5b185 0 5 (187108982374565) box23068_12_gram135 box23068_12_gram136
theorem box23068_12_gram134_checked : box23068_12_gram134.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram80_right = true :=
  Tree.checkToFrom_split_eq box23068_12_gram134_run box23068_12_gram134_left_eq box23068_12_gram134_right_eq box23068_12_gram135_checked box23068_12_gram136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
