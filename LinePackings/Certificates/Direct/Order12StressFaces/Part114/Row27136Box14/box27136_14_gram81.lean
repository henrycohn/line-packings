module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box14.Bounds

/-! # Gram checks for row 27136 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram80_left.bind (run row27136Orientation.signs 4 0x71a4a1947194a974))).map Grid.toRows)
private def box27136_14_gram81_run0 : Option (Grid 12) := box27136_14_gram81_run0Rows.map Grid.ofRows
private theorem box27136_14_gram81_run0_eq : (box27136_14_gram80_left.bind (run row27136Orientation.signs 4 0x71a4a1947194a974)) = box27136_14_gram81_run0 := by decide +kernel

private theorem box27136_14_gram81_run : box27136_14_gram80_left.bind (run row27136Orientation.signs 4 0x71a4a1947194a974) = box27136_14_gram81_run0 :=
  box27136_14_gram81_run0_eq

private def box27136_14_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram81_run0 0 0 3 7 (132061714218579) false).map Grid.toRows)
private def box27136_14_gram81_left : Option (Grid 12) := box27136_14_gram81_leftRows.map Grid.ofRows
private theorem box27136_14_gram81_left_eq : splitChild? row27136Orientation.signs box27136_14_gram81_run0 0 0 3 7 (132061714218579) false = box27136_14_gram81_left := by decide +kernel

private def box27136_14_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram81_run0 0 0 3 7 (132061714218579) true).map Grid.toRows)
private def box27136_14_gram81_right : Option (Grid 12) := box27136_14_gram81_rightRows.map Grid.ofRows
private theorem box27136_14_gram81_right_eq : splitChild? row27136Orientation.signs box27136_14_gram81_run0 0 0 3 7 (132061714218579) true = box27136_14_gram81_right := by decide +kernel

private def box27136_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram81_left.bind (run row27136Orientation.signs 32 0xb398937454b39781b4a071a4a07250b1a1b5a2b3ba53b043b498b398b198b296b9a3b0a3ba539281ba51a140b198b9738273a072b1a59374a274917497814271423121803210a197a97491749781827121808273814380433210847321808430b0838273807371437043))).map Grid.toRows)
private def box27136_14_gram82_run0 : Option (Grid 12) := box27136_14_gram82_run0Rows.map Grid.ofRows
private theorem box27136_14_gram82_run0_eq : (box27136_14_gram81_left.bind (run row27136Orientation.signs 32 0xb398937454b39781b4a071a4a07250b1a1b5a2b3ba53b043b498b398b198b296b9a3b0a3ba539281ba51a140b198b9738273a072b1a59374a274917497814271423121803210a197a97491749781827121808273814380433210847321808430b0838273807371437043)) = box27136_14_gram82_run0 := by decide +kernel

private def box27136_14_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram82_run0.bind (run row27136Orientation.signs 21 0xb398937454b39781b4a071a4a07250b1a1b5a2b3ba53b043b498b398b198b296b9a3b0a3ba539281ba51))).map Grid.toRows)
private def box27136_14_gram82_run32 : Option (Grid 12) := box27136_14_gram82_run32Rows.map Grid.ofRows
private theorem box27136_14_gram82_run32_eq : (box27136_14_gram82_run0.bind (run row27136Orientation.signs 21 0xb398937454b39781b4a071a4a07250b1a1b5a2b3ba53b043b498b398b198b296b9a3b0a3ba539281ba51)) = box27136_14_gram82_run32 := by decide +kernel

private theorem box27136_14_gram82_run : box27136_14_gram81_left.bind (run row27136Orientation.signs 53 0xb398937454b39781b4a071a4a07250b1a1b5a2b3ba53b043b498b398b198b296b9a3b0a3ba539281ba51a140b198b9738273a072b1a59374a274917497814271423121803210a197a97491749781827121808273814380433210847321808430b0838273807371437043) = box27136_14_gram82_run32 :=
  run_from_eq row27136Orientation.signs 32 21 0xb398937454b39781b4a071a4a07250b1a1b5a2b3ba53b043b498b398b198b296b9a3b0a3ba539281ba51a140b198b9738273a072b1a59374a274917497814271423121803210a197a97491749781827121808273814380433210847321808430b0838273807371437043 box27136_14_gram82_run0_eq (box27136_14_gram82_run32_eq)

private def box27136_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram82_run32 0 0 4 7 (-48901897944196) false).map Grid.toRows)
private def box27136_14_gram82_left : Option (Grid 12) := box27136_14_gram82_leftRows.map Grid.ofRows
private theorem box27136_14_gram82_left_eq : splitChild? row27136Orientation.signs box27136_14_gram82_run32 0 0 4 7 (-48901897944196) false = box27136_14_gram82_left := by decide +kernel

private def box27136_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram82_run32 0 0 4 7 (-48901897944196) true).map Grid.toRows)
private def box27136_14_gram82_right : Option (Grid 12) := box27136_14_gram82_rightRows.map Grid.ofRows
private theorem box27136_14_gram82_right_eq : splitChild? row27136Orientation.signs box27136_14_gram82_run32 0 0 4 7 (-48901897944196) true = box27136_14_gram82_right := by decide +kernel

private def box27136_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram82_left.bind (run row27136Orientation.signs 24 0x70b4b7a4b0a4ba53b78153417041b4a054a0ba40a340b498b398b19871a493749174a07454b3847371437043a0415041))).map Grid.toRows)
private def box27136_14_gram83_run0 : Option (Grid 12) := box27136_14_gram83_run0Rows.map Grid.ofRows
private theorem box27136_14_gram83_run0_eq : (box27136_14_gram82_left.bind (run row27136Orientation.signs 24 0x70b4b7a4b0a4ba53b78153417041b4a054a0ba40a340b498b398b19871a493749174a07454b3847371437043a0415041)) = box27136_14_gram83_run0 := by decide +kernel

private theorem box27136_14_gram83_run : box27136_14_gram82_left.bind (run row27136Orientation.signs 24 0x70b4b7a4b0a4ba53b78153417041b4a054a0ba40a340b498b398b19871a493749174a07454b3847371437043a0415041) = box27136_14_gram83_run0 :=
  box27136_14_gram83_run0_eq

def box27136_14_gram83 : Tree 12 := .close 24 0x70b4b7a4b0a4ba53b78153417041b4a054a0ba40a340b498b398b19871a493749174a07454b3847371437043a0415041
private theorem box27136_14_gram83_checked : box27136_14_gram83.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram82_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram83_run (by decide +kernel)

private def box27136_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram82_right.bind (run row27136Orientation.signs 32 0x92bab2a9a9b8b2969276a974a274a2b3b9a3ba5376429781928182715341423121803210b39854a76497b296a394a9749374917454b3b9a38273ba5381438043769297819281827142717541b4a0218032703210b498b398927671a4a8749374917484738073ba53714370437692))).map Grid.toRows)
private def box27136_14_gram84_run0 : Option (Grid 12) := box27136_14_gram84_run0Rows.map Grid.ofRows
private theorem box27136_14_gram84_run0_eq : (box27136_14_gram82_right.bind (run row27136Orientation.signs 32 0x92bab2a9a9b8b2969276a974a274a2b3b9a3ba5376429781928182715341423121803210b39854a76497b296a394a9749374917454b3b9a38273ba5381438043769297819281827142717541b4a0218032703210b498b398927671a4a8749374917484738073ba53714370437692)) = box27136_14_gram84_run0 := by decide +kernel

private def box27136_14_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram84_run0.bind (run row27136Orientation.signs 23 0x92bab2a9a9b8b2969276a974a274a2b3b9a3ba5376429781928182715341423121803210b39854a76497b296a394))).map Grid.toRows)
private def box27136_14_gram84_run32 : Option (Grid 12) := box27136_14_gram84_run32Rows.map Grid.ofRows
private theorem box27136_14_gram84_run32_eq : (box27136_14_gram84_run0.bind (run row27136Orientation.signs 23 0x92bab2a9a9b8b2969276a974a274a2b3b9a3ba5376429781928182715341423121803210b39854a76497b296a394)) = box27136_14_gram84_run32 := by decide +kernel

private theorem box27136_14_gram84_run : box27136_14_gram82_right.bind (run row27136Orientation.signs 55 0x92bab2a9a9b8b2969276a974a274a2b3b9a3ba5376429781928182715341423121803210b39854a76497b296a394a9749374917454b3b9a38273ba5381438043769297819281827142717541b4a0218032703210b498b398927671a4a8749374917484738073ba53714370437692) = box27136_14_gram84_run32 :=
  run_from_eq row27136Orientation.signs 32 23 0x92bab2a9a9b8b2969276a974a274a2b3b9a3ba5376429781928182715341423121803210b39854a76497b296a394a9749374917454b3b9a38273ba5381438043769297819281827142717541b4a0218032703210b498b398927671a4a8749374917484738073ba53714370437692 box27136_14_gram84_run0_eq (box27136_14_gram84_run32_eq)

def box27136_14_gram84 : Tree 12 := .close 55 0x92bab2a9a9b8b2969276a974a274a2b3b9a3ba5376429781928182715341423121803210b39854a76497b296a394a9749374917454b3b9a38273ba5381438043769297819281827142717541b4a0218032703210b498b398927671a4a8749374917484738073ba53714370437692
private theorem box27136_14_gram84_checked : box27136_14_gram84.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram82_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram84_run (by decide +kernel)

def box27136_14_gram82 : Tree 12 := .split 53 0xb398937454b39781b4a071a4a07250b1a1b5a2b3ba53b043b498b398b198b296b9a3b0a3ba539281ba51a140b198b9738273a072b1a59374a274917497814271423121803210a197a97491749781827121808273814380433210847321808430b0838273807371437043 4 7 (-48901897944196) box27136_14_gram83 box27136_14_gram84
private theorem box27136_14_gram82_checked : box27136_14_gram82.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram81_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram82_run box27136_14_gram82_left_eq box27136_14_gram82_right_eq box27136_14_gram83_checked box27136_14_gram84_checked

private def box27136_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram81_right.bind (run row27136Orientation.signs 2 0x60727043))).map Grid.toRows)
private def box27136_14_gram85_run0 : Option (Grid 12) := box27136_14_gram85_run0Rows.map Grid.ofRows
private theorem box27136_14_gram85_run0_eq : (box27136_14_gram81_right.bind (run row27136Orientation.signs 2 0x60727043)) = box27136_14_gram85_run0 := by decide +kernel

private theorem box27136_14_gram85_run : box27136_14_gram81_right.bind (run row27136Orientation.signs 2 0x60727043) = box27136_14_gram85_run0 :=
  box27136_14_gram85_run0_eq

private def box27136_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram85_run0 0 0 4 7 (-48901897944196) false).map Grid.toRows)
private def box27136_14_gram85_left : Option (Grid 12) := box27136_14_gram85_leftRows.map Grid.ofRows
private theorem box27136_14_gram85_left_eq : splitChild? row27136Orientation.signs box27136_14_gram85_run0 0 0 4 7 (-48901897944196) false = box27136_14_gram85_left := by decide +kernel

private def box27136_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram85_run0 0 0 4 7 (-48901897944196) true).map Grid.toRows)
private def box27136_14_gram85_right : Option (Grid 12) := box27136_14_gram85_rightRows.map Grid.ofRows
private theorem box27136_14_gram85_right_eq : splitChild? row27136Orientation.signs box27136_14_gram85_run0 0 0 4 7 (-48901897944196) true = box27136_14_gram85_right := by decide +kernel

private def box27136_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram85_left.bind (run row27136Orientation.signs 3 0xa194a094a974))).map Grid.toRows)
private def box27136_14_gram86_run0 : Option (Grid 12) := box27136_14_gram86_run0Rows.map Grid.ofRows
private theorem box27136_14_gram86_run0_eq : (box27136_14_gram85_left.bind (run row27136Orientation.signs 3 0xa194a094a974)) = box27136_14_gram86_run0 := by decide +kernel

private theorem box27136_14_gram86_run : box27136_14_gram85_left.bind (run row27136Orientation.signs 3 0xa194a094a974) = box27136_14_gram86_run0 :=
  box27136_14_gram86_run0_eq

private def box27136_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram86_run0 0 0 3 7 (137580836184574) false).map Grid.toRows)
private def box27136_14_gram86_left : Option (Grid 12) := box27136_14_gram86_leftRows.map Grid.ofRows
private theorem box27136_14_gram86_left_eq : splitChild? row27136Orientation.signs box27136_14_gram86_run0 0 0 3 7 (137580836184574) false = box27136_14_gram86_left := by decide +kernel

private def box27136_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram86_run0 0 0 3 7 (137580836184574) true).map Grid.toRows)
private def box27136_14_gram86_right : Option (Grid 12) := box27136_14_gram86_rightRows.map Grid.ofRows
private theorem box27136_14_gram86_right_eq : splitChild? row27136Orientation.signs box27136_14_gram86_run0 0 0 3 7 (137580836184574) true = box27136_14_gram86_right := by decide +kernel

private def box27136_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram86_left.bind (run row27136Orientation.signs 32 0xb1a5ba53ba40b498b398b1989174b9a3b0a3ba538143b0439781ba51b498b19893849174a07484738143b982978192818271a341a041218082708430b087a17491748173807371437043))).map Grid.toRows)
private def box27136_14_gram87_run0 : Option (Grid 12) := box27136_14_gram87_run0Rows.map Grid.ofRows
private theorem box27136_14_gram87_run0_eq : (box27136_14_gram86_left.bind (run row27136Orientation.signs 32 0xb1a5ba53ba40b498b398b1989174b9a3b0a3ba538143b0439781ba51b498b19893849174a07484738143b982978192818271a341a041218082708430b087a17491748173807371437043)) = box27136_14_gram87_run0 := by decide +kernel

private def box27136_14_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram87_run0.bind (run row27136Orientation.signs 5 0xb1a5ba53ba40b498b398))).map Grid.toRows)
private def box27136_14_gram87_run32 : Option (Grid 12) := box27136_14_gram87_run32Rows.map Grid.ofRows
private theorem box27136_14_gram87_run32_eq : (box27136_14_gram87_run0.bind (run row27136Orientation.signs 5 0xb1a5ba53ba40b498b398)) = box27136_14_gram87_run32 := by decide +kernel

private theorem box27136_14_gram87_run : box27136_14_gram86_left.bind (run row27136Orientation.signs 37 0xb1a5ba53ba40b498b398b1989174b9a3b0a3ba538143b0439781ba51b498b19893849174a07484738143b982978192818271a341a041218082708430b087a17491748173807371437043) = box27136_14_gram87_run32 :=
  run_from_eq row27136Orientation.signs 32 5 0xb1a5ba53ba40b498b398b1989174b9a3b0a3ba538143b0439781ba51b498b19893849174a07484738143b982978192818271a341a041218082708430b087a17491748173807371437043 box27136_14_gram87_run0_eq (box27136_14_gram87_run32_eq)

def box27136_14_gram87 : Tree 12 := .close 37 0xb1a5ba53ba40b498b398b1989174b9a3b0a3ba538143b0439781ba51b498b19893849174a07484738143b982978192818271a341a041218082708430b087a17491748173807371437043
private theorem box27136_14_gram87_checked : box27136_14_gram87.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram86_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram87_run (by decide +kernel)

private def box27136_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram86_right.bind (run row27136Orientation.signs 8 0x80436072218084738273807371437043))).map Grid.toRows)
private def box27136_14_gram88_run0 : Option (Grid 12) := box27136_14_gram88_run0Rows.map Grid.ofRows
private theorem box27136_14_gram88_run0_eq : (box27136_14_gram86_right.bind (run row27136Orientation.signs 8 0x80436072218084738273807371437043)) = box27136_14_gram88_run0 := by decide +kernel

private theorem box27136_14_gram88_run : box27136_14_gram86_right.bind (run row27136Orientation.signs 8 0x80436072218084738273807371437043) = box27136_14_gram88_run0 :=
  box27136_14_gram88_run0_eq

private def box27136_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram88_run0 0 0 4 7 (-52255820558444) false).map Grid.toRows)
private def box27136_14_gram88_left : Option (Grid 12) := box27136_14_gram88_leftRows.map Grid.ofRows
private theorem box27136_14_gram88_left_eq : splitChild? row27136Orientation.signs box27136_14_gram88_run0 0 0 4 7 (-52255820558444) false = box27136_14_gram88_left := by decide +kernel

private def box27136_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram88_run0 0 0 4 7 (-52255820558444) true).map Grid.toRows)
private def box27136_14_gram88_right : Option (Grid 12) := box27136_14_gram88_rightRows.map Grid.ofRows
private theorem box27136_14_gram88_right_eq : splitChild? row27136Orientation.signs box27136_14_gram88_run0 0 0 4 7 (-52255820558444) true = box27136_14_gram88_right := by decide +kernel

private def box27136_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram88_left.bind (run row27136Orientation.signs 12 0x50419276639454a350a37692927171406497a3749374a074))).map Grid.toRows)
private def box27136_14_gram89_run0 : Option (Grid 12) := box27136_14_gram89_run0Rows.map Grid.ofRows
private theorem box27136_14_gram89_run0_eq : (box27136_14_gram88_left.bind (run row27136Orientation.signs 12 0x50419276639454a350a37692927171406497a3749374a074)) = box27136_14_gram89_run0 := by decide +kernel

private theorem box27136_14_gram89_run : box27136_14_gram88_left.bind (run row27136Orientation.signs 12 0x50419276639454a350a37692927171406497a3749374a074) = box27136_14_gram89_run0 :=
  box27136_14_gram89_run0_eq

private def box27136_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram89_run0 0 0 3 7 (140340397167571) false).map Grid.toRows)
private def box27136_14_gram89_left : Option (Grid 12) := box27136_14_gram89_leftRows.map Grid.ofRows
private theorem box27136_14_gram89_left_eq : splitChild? row27136Orientation.signs box27136_14_gram89_run0 0 0 3 7 (140340397167571) false = box27136_14_gram89_left := by decide +kernel

private def box27136_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram89_run0 0 0 3 7 (140340397167571) true).map Grid.toRows)
private def box27136_14_gram89_right : Option (Grid 12) := box27136_14_gram89_rightRows.map Grid.ofRows
private theorem box27136_14_gram89_right_eq : splitChild? row27136Orientation.signs box27136_14_gram89_run0 0 0 3 7 (140340397167571) true = box27136_14_gram89_right := by decide +kernel

private def box27136_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram89_left.bind (run row27136Orientation.signs 30 0xb2a8a297b2969276a974a874b9a38473ba5376929781928184718271a841a341534154a021808270a974a1749174a074978384738173807371437043))).map Grid.toRows)
private def box27136_14_gram90_run0 : Option (Grid 12) := box27136_14_gram90_run0Rows.map Grid.ofRows
private theorem box27136_14_gram90_run0_eq : (box27136_14_gram89_left.bind (run row27136Orientation.signs 30 0xb2a8a297b2969276a974a874b9a38473ba5376929781928184718271a841a341534154a021808270a974a1749174a074978384738173807371437043)) = box27136_14_gram90_run0 := by decide +kernel

private theorem box27136_14_gram90_run : box27136_14_gram89_left.bind (run row27136Orientation.signs 30 0xb2a8a297b2969276a974a874b9a38473ba5376929781928184718271a841a341534154a021808270a974a1749174a074978384738173807371437043) = box27136_14_gram90_run0 :=
  box27136_14_gram90_run0_eq

def box27136_14_gram90 : Tree 12 := .close 30 0xb2a8a297b2969276a974a874b9a38473ba5376929781928184718271a841a341534154a021808270a974a1749174a074978384738173807371437043
private theorem box27136_14_gram90_checked : box27136_14_gram90.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram89_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram90_run (by decide +kernel)

private def box27136_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram89_right.bind (run row27136Orientation.signs 32 0x706276a960a9a697a974a6b390629781927163a0762063a960a9a697a974a6b38173ba53769260729781928182712180714063a9a697a974a37493749174a07490748173807371437043))).map Grid.toRows)
private def box27136_14_gram91_run0 : Option (Grid 12) := box27136_14_gram91_run0Rows.map Grid.ofRows
private theorem box27136_14_gram91_run0_eq : (box27136_14_gram89_right.bind (run row27136Orientation.signs 32 0x706276a960a9a697a974a6b390629781927163a0762063a960a9a697a974a6b38173ba53769260729781928182712180714063a9a697a974a37493749174a07490748173807371437043)) = box27136_14_gram91_run0 := by decide +kernel

private def box27136_14_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram91_run0.bind (run row27136Orientation.signs 5 0x706276a960a9a697a974))).map Grid.toRows)
private def box27136_14_gram91_run32 : Option (Grid 12) := box27136_14_gram91_run32Rows.map Grid.ofRows
private theorem box27136_14_gram91_run32_eq : (box27136_14_gram91_run0.bind (run row27136Orientation.signs 5 0x706276a960a9a697a974)) = box27136_14_gram91_run32 := by decide +kernel

private theorem box27136_14_gram91_run : box27136_14_gram89_right.bind (run row27136Orientation.signs 37 0x706276a960a9a697a974a6b390629781927163a0762063a960a9a697a974a6b38173ba53769260729781928182712180714063a9a697a974a37493749174a07490748173807371437043) = box27136_14_gram91_run32 :=
  run_from_eq row27136Orientation.signs 32 5 0x706276a960a9a697a974a6b390629781927163a0762063a960a9a697a974a6b38173ba53769260729781928182712180714063a9a697a974a37493749174a07490748173807371437043 box27136_14_gram91_run0_eq (box27136_14_gram91_run32_eq)

def box27136_14_gram91 : Tree 12 := .close 37 0x706276a960a9a697a974a6b390629781927163a0762063a960a9a697a974a6b38173ba53769260729781928182712180714063a9a697a974a37493749174a07490748173807371437043
private theorem box27136_14_gram91_checked : box27136_14_gram91.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram89_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram91_run (by decide +kernel)

def box27136_14_gram89 : Tree 12 := .split 12 0x50419276639454a350a37692927171406497a3749374a074 3 7 (140340397167571) box27136_14_gram90 box27136_14_gram91
private theorem box27136_14_gram89_checked : box27136_14_gram89.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram88_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram89_run box27136_14_gram89_left_eq box27136_14_gram89_right_eq box27136_14_gram90_checked box27136_14_gram91_checked

private def box27136_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram88_right.bind (run row27136Orientation.signs 32 0xa1b5ba6363a0a64063a960a9b198a69764976394a974a67493749174814376926492b9826472978192819081847182714271218082709276a374a1749174a0748173807371437043769292717140))).map Grid.toRows)
private def box27136_14_gram92_run0 : Option (Grid 12) := box27136_14_gram92_run0Rows.map Grid.ofRows
private theorem box27136_14_gram92_run0_eq : (box27136_14_gram88_right.bind (run row27136Orientation.signs 32 0xa1b5ba6363a0a64063a960a9b198a69764976394a974a67493749174814376926492b9826472978192819081847182714271218082709276a374a1749174a0748173807371437043769292717140)) = box27136_14_gram92_run0 := by decide +kernel

private def box27136_14_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram92_run0.bind (run row27136Orientation.signs 7 0xa1b5ba6363a0a64063a960a9b198))).map Grid.toRows)
private def box27136_14_gram92_run32 : Option (Grid 12) := box27136_14_gram92_run32Rows.map Grid.ofRows
private theorem box27136_14_gram92_run32_eq : (box27136_14_gram92_run0.bind (run row27136Orientation.signs 7 0xa1b5ba6363a0a64063a960a9b198)) = box27136_14_gram92_run32 := by decide +kernel

private theorem box27136_14_gram92_run : box27136_14_gram88_right.bind (run row27136Orientation.signs 39 0xa1b5ba6363a0a64063a960a9b198a69764976394a974a67493749174814376926492b9826472978192819081847182714271218082709276a374a1749174a0748173807371437043769292717140) = box27136_14_gram92_run32 :=
  run_from_eq row27136Orientation.signs 32 7 0xa1b5ba6363a0a64063a960a9b198a69764976394a974a67493749174814376926492b9826472978192819081847182714271218082709276a374a1749174a0748173807371437043769292717140 box27136_14_gram92_run0_eq (box27136_14_gram92_run32_eq)

def box27136_14_gram92 : Tree 12 := .close 39 0xa1b5ba6363a0a64063a960a9b198a69764976394a974a67493749174814376926492b9826472978192819081847182714271218082709276a374a1749174a0748173807371437043769292717140
private theorem box27136_14_gram92_checked : box27136_14_gram92.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram88_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram92_run (by decide +kernel)

def box27136_14_gram88 : Tree 12 := .split 8 0x80436072218084738273807371437043 4 7 (-52255820558444) box27136_14_gram89 box27136_14_gram92
private theorem box27136_14_gram88_checked : box27136_14_gram88.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram86_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram88_run box27136_14_gram88_left_eq box27136_14_gram88_right_eq box27136_14_gram89_checked box27136_14_gram92_checked

def box27136_14_gram86 : Tree 12 := .split 3 0xa194a094a974 3 7 (137580836184574) box27136_14_gram87 box27136_14_gram88
private theorem box27136_14_gram86_checked : box27136_14_gram86.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram85_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram86_run box27136_14_gram86_left_eq box27136_14_gram86_right_eq box27136_14_gram87_checked box27136_14_gram88_checked

private def box27136_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram85_right.bind (run row27136Orientation.signs 32 0xa6976497328752b3a07290628291a0413210b2969276a1b56074a2b3b9a352a3ba53b043769292819081827121803210b498b398b1986497b2969276a97493749174b9a3b0a3ba537692a0728291978192818271ba512180b198927661b5b1a5a194a9749374a27491747692b982978192818271427121808273814380438473827132708430b083807371437043))).map Grid.toRows)
private def box27136_14_gram93_run0 : Option (Grid 12) := box27136_14_gram93_run0Rows.map Grid.ofRows
private theorem box27136_14_gram93_run0_eq : (box27136_14_gram85_right.bind (run row27136Orientation.signs 32 0xa6976497328752b3a07290628291a0413210b2969276a1b56074a2b3b9a352a3ba53b043769292819081827121803210b498b398b1986497b2969276a97493749174b9a3b0a3ba537692a0728291978192818271ba512180b198927661b5b1a5a194a9749374a27491747692b982978192818271427121808273814380438473827132708430b083807371437043)) = box27136_14_gram93_run0 := by decide +kernel

private def box27136_14_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram93_run0.bind (run row27136Orientation.signs 32 0xa6976497328752b3a07290628291a0413210b2969276a1b56074a2b3b9a352a3ba53b043769292819081827121803210b498b398b1986497b2969276a97493749174b9a3b0a3ba537692a0728291))).map Grid.toRows)
private def box27136_14_gram93_run32 : Option (Grid 12) := box27136_14_gram93_run32Rows.map Grid.ofRows
private theorem box27136_14_gram93_run32_eq : (box27136_14_gram93_run0.bind (run row27136Orientation.signs 32 0xa6976497328752b3a07290628291a0413210b2969276a1b56074a2b3b9a352a3ba53b043769292819081827121803210b498b398b1986497b2969276a97493749174b9a3b0a3ba537692a0728291)) = box27136_14_gram93_run32 := by decide +kernel

private def box27136_14_gram93_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram93_run32.bind (run row27136Orientation.signs 7 0xa6976497328752b3a07290628291))).map Grid.toRows)
private def box27136_14_gram93_run64 : Option (Grid 12) := box27136_14_gram93_run64Rows.map Grid.ofRows
private theorem box27136_14_gram93_run64_eq : (box27136_14_gram93_run32.bind (run row27136Orientation.signs 7 0xa6976497328752b3a07290628291)) = box27136_14_gram93_run64 := by decide +kernel

private theorem box27136_14_gram93_run : box27136_14_gram85_right.bind (run row27136Orientation.signs 71 0xa6976497328752b3a07290628291a0413210b2969276a1b56074a2b3b9a352a3ba53b043769292819081827121803210b498b398b1986497b2969276a97493749174b9a3b0a3ba537692a0728291978192818271ba512180b198927661b5b1a5a194a9749374a27491747692b982978192818271427121808273814380438473827132708430b083807371437043) = box27136_14_gram93_run64 :=
  run_from_eq row27136Orientation.signs 32 39 0xa6976497328752b3a07290628291a0413210b2969276a1b56074a2b3b9a352a3ba53b043769292819081827121803210b498b398b1986497b2969276a97493749174b9a3b0a3ba537692a0728291978192818271ba512180b198927661b5b1a5a194a9749374a27491747692b982978192818271427121808273814380438473827132708430b083807371437043 box27136_14_gram93_run0_eq (run_from_eq row27136Orientation.signs 32 7 0xa6976497328752b3a07290628291a0413210b2969276a1b56074a2b3b9a352a3ba53b043769292819081827121803210b498b398b1986497b2969276a97493749174b9a3b0a3ba537692a0728291 box27136_14_gram93_run32_eq (box27136_14_gram93_run64_eq))

private def box27136_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram93_run64 0 0 3 7 (137580836184574) false).map Grid.toRows)
private def box27136_14_gram93_left : Option (Grid 12) := box27136_14_gram93_leftRows.map Grid.ofRows
private theorem box27136_14_gram93_left_eq : splitChild? row27136Orientation.signs box27136_14_gram93_run64 0 0 3 7 (137580836184574) false = box27136_14_gram93_left := by decide +kernel

private def box27136_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram93_run64 0 0 3 7 (137580836184574) true).map Grid.toRows)
private def box27136_14_gram93_right : Option (Grid 12) := box27136_14_gram93_rightRows.map Grid.ofRows
private theorem box27136_14_gram93_right_eq : splitChild? row27136Orientation.signs box27136_14_gram93_run64 0 0 3 7 (137580836184574) true = box27136_14_gram93_right := by decide +kernel

private def box27136_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram93_left.bind (run row27136Orientation.signs 32 0x716575b4b7a475a4b784617465b354b365a3ba53a6926192647276429281827142715341b721b4a054a08490218064706370ba40a940a340762063a9b498b398b198a6976497b29692768094938491746174a0746074a6b354b3a2b3b9a38473807371437043906276429281827142315021b4a0218093406320))).map Grid.toRows)
private def box27136_14_gram94_run0 : Option (Grid 12) := box27136_14_gram94_run0Rows.map Grid.ofRows
private theorem box27136_14_gram94_run0_eq : (box27136_14_gram93_left.bind (run row27136Orientation.signs 32 0x716575b4b7a475a4b784617465b354b365a3ba53a6926192647276429281827142715341b721b4a054a08490218064706370ba40a940a340762063a9b498b398b198a6976497b29692768094938491746174a0746074a6b354b3a2b3b9a38473807371437043906276429281827142315021b4a0218093406320)) = box27136_14_gram94_run0 := by decide +kernel

private def box27136_14_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram94_run0.bind (run row27136Orientation.signs 29 0x716575b4b7a475a4b784617465b354b365a3ba53a6926192647276429281827142715341b721b4a054a08490218064706370ba40a940a3407620))).map Grid.toRows)
private def box27136_14_gram94_run32 : Option (Grid 12) := box27136_14_gram94_run32Rows.map Grid.ofRows
private theorem box27136_14_gram94_run32_eq : (box27136_14_gram94_run0.bind (run row27136Orientation.signs 29 0x716575b4b7a475a4b784617465b354b365a3ba53a6926192647276429281827142715341b721b4a054a08490218064706370ba40a940a3407620)) = box27136_14_gram94_run32 := by decide +kernel

private theorem box27136_14_gram94_run : box27136_14_gram93_left.bind (run row27136Orientation.signs 61 0x716575b4b7a475a4b784617465b354b365a3ba53a6926192647276429281827142715341b721b4a054a08490218064706370ba40a940a340762063a9b498b398b198a6976497b29692768094938491746174a0746074a6b354b3a2b3b9a38473807371437043906276429281827142315021b4a0218093406320) = box27136_14_gram94_run32 :=
  run_from_eq row27136Orientation.signs 32 29 0x716575b4b7a475a4b784617465b354b365a3ba53a6926192647276429281827142715341b721b4a054a08490218064706370ba40a940a340762063a9b498b398b198a6976497b29692768094938491746174a0746074a6b354b3a2b3b9a38473807371437043906276429281827142315021b4a0218093406320 box27136_14_gram94_run0_eq (box27136_14_gram94_run32_eq)

def box27136_14_gram94 : Tree 12 := .close 61 0x716575b4b7a475a4b784617465b354b365a3ba53a6926192647276429281827142715341b721b4a054a08490218064706370ba40a940a340762063a9b498b398b198a6976497b29692768094938491746174a0746074a6b354b3a2b3b9a38473807371437043906276429281827142315021b4a0218093406320
private theorem box27136_14_gram94_checked : box27136_14_gram94.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram93_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram94_run (by decide +kernel)

private def box27136_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram93_right.bind (run row27136Orientation.signs 32 0x6240642042ba60a942a7a6976497a297b296a2969276a9749074a6b3ba53a692769260729062978192818271b9a02180a3406320b4983287a3749174a074a2b38473807371437043609282912180))).map Grid.toRows)
private def box27136_14_gram95_run0 : Option (Grid 12) := box27136_14_gram95_run0Rows.map Grid.ofRows
private theorem box27136_14_gram95_run0_eq : (box27136_14_gram93_right.bind (run row27136Orientation.signs 32 0x6240642042ba60a942a7a6976497a297b296a2969276a9749074a6b3ba53a692769260729062978192818271b9a02180a3406320b4983287a3749174a074a2b38473807371437043609282912180)) = box27136_14_gram95_run0 := by decide +kernel

private def box27136_14_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram95_run0.bind (run row27136Orientation.signs 7 0x6240642042ba60a942a7a6976497))).map Grid.toRows)
private def box27136_14_gram95_run32 : Option (Grid 12) := box27136_14_gram95_run32Rows.map Grid.ofRows
private theorem box27136_14_gram95_run32_eq : (box27136_14_gram95_run0.bind (run row27136Orientation.signs 7 0x6240642042ba60a942a7a6976497)) = box27136_14_gram95_run32 := by decide +kernel

private theorem box27136_14_gram95_run : box27136_14_gram93_right.bind (run row27136Orientation.signs 39 0x6240642042ba60a942a7a6976497a297b296a2969276a9749074a6b3ba53a692769260729062978192818271b9a02180a3406320b4983287a3749174a074a2b38473807371437043609282912180) = box27136_14_gram95_run32 :=
  run_from_eq row27136Orientation.signs 32 7 0x6240642042ba60a942a7a6976497a297b296a2969276a9749074a6b3ba53a692769260729062978192818271b9a02180a3406320b4983287a3749174a074a2b38473807371437043609282912180 box27136_14_gram95_run0_eq (box27136_14_gram95_run32_eq)

def box27136_14_gram95 : Tree 12 := .close 39 0x6240642042ba60a942a7a6976497a297b296a2969276a9749074a6b3ba53a692769260729062978192818271b9a02180a3406320b4983287a3749174a074a2b38473807371437043609282912180
private theorem box27136_14_gram95_checked : box27136_14_gram95.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram93_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram95_run (by decide +kernel)

def box27136_14_gram93 : Tree 12 := .split 71 0xa6976497328752b3a07290628291a0413210b2969276a1b56074a2b3b9a352a3ba53b043769292819081827121803210b498b398b1986497b2969276a97493749174b9a3b0a3ba537692a0728291978192818271ba512180b198927661b5b1a5a194a9749374a27491747692b982978192818271427121808273814380438473827132708430b083807371437043 3 7 (137580836184574) box27136_14_gram94 box27136_14_gram95
private theorem box27136_14_gram93_checked : box27136_14_gram93.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram85_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram93_run box27136_14_gram93_left_eq box27136_14_gram93_right_eq box27136_14_gram94_checked box27136_14_gram95_checked

def box27136_14_gram85 : Tree 12 := .split 2 0x60727043 4 7 (-48901897944196) box27136_14_gram86 box27136_14_gram93
private theorem box27136_14_gram85_checked : box27136_14_gram85.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram81_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram85_run box27136_14_gram85_left_eq box27136_14_gram85_right_eq box27136_14_gram86_checked box27136_14_gram93_checked

def box27136_14_gram81 : Tree 12 := .split 4 0x71a4a1947194a974 3 7 (132061714218579) box27136_14_gram82 box27136_14_gram85
theorem box27136_14_gram81_checked : box27136_14_gram81.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram80_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram81_run box27136_14_gram81_left_eq box27136_14_gram81_right_eq box27136_14_gram82_checked box27136_14_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
