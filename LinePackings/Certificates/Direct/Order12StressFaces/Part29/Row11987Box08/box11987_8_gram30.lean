module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box08.Bounds

/-! # Gram checks for row 11987 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11987_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram0_right.bind (run row11987Orientation.signs 6 0xb085a085b875b07560528750))).map Grid.toRows)
private def box11987_8_gram30_run0 : Option (Grid 12) := box11987_8_gram30_run0Rows.map Grid.ofRows
private theorem box11987_8_gram30_run0_eq : (box11987_8_gram0_right.bind (run row11987Orientation.signs 6 0xb085a085b875b07560528750)) = box11987_8_gram30_run0 := by decide +kernel

private theorem box11987_8_gram30_run : box11987_8_gram0_right.bind (run row11987Orientation.signs 6 0xb085a085b875b07560528750) = box11987_8_gram30_run0 :=
  box11987_8_gram30_run0_eq

private def box11987_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram30_run0 0 0 0 7 (74572417838325) false).map Grid.toRows)
private def box11987_8_gram30_left : Option (Grid 12) := box11987_8_gram30_leftRows.map Grid.ofRows
private theorem box11987_8_gram30_left_eq : splitChild? row11987Orientation.signs box11987_8_gram30_run0 0 0 0 7 (74572417838325) false = box11987_8_gram30_left := by decide +kernel

private def box11987_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram30_run0 0 0 0 7 (74572417838325) true).map Grid.toRows)
private def box11987_8_gram30_right : Option (Grid 12) := box11987_8_gram30_rightRows.map Grid.ofRows
private theorem box11987_8_gram30_right_eq : splitChild? row11987Orientation.signs box11987_8_gram30_run0 0 0 0 7 (74572417838325) true = box11987_8_gram30_right := by decide +kernel

private def box11987_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram30_left.bind (run row11987Orientation.signs 3 0x421040712170))).map Grid.toRows)
private def box11987_8_gram31_run0 : Option (Grid 12) := box11987_8_gram31_run0Rows.map Grid.ofRows
private theorem box11987_8_gram31_run0_eq : (box11987_8_gram30_left.bind (run row11987Orientation.signs 3 0x421040712170)) = box11987_8_gram31_run0 := by decide +kernel

private theorem box11987_8_gram31_run : box11987_8_gram30_left.bind (run row11987Orientation.signs 3 0x421040712170) = box11987_8_gram31_run0 :=
  box11987_8_gram31_run0_eq

private def box11987_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram31_run0 0 0 0 5 (149617984127903) false).map Grid.toRows)
private def box11987_8_gram31_left : Option (Grid 12) := box11987_8_gram31_leftRows.map Grid.ofRows
private theorem box11987_8_gram31_left_eq : splitChild? row11987Orientation.signs box11987_8_gram31_run0 0 0 0 5 (149617984127903) false = box11987_8_gram31_left := by decide +kernel

private def box11987_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram31_run0 0 0 0 5 (149617984127903) true).map Grid.toRows)
private def box11987_8_gram31_right : Option (Grid 12) := box11987_8_gram31_rightRows.map Grid.ofRows
private theorem box11987_8_gram31_right_eq : splitChild? row11987Orientation.signs box11987_8_gram31_run0 0 0 0 5 (149617984127903) true = box11987_8_gram31_right := by decide +kernel

private theorem box11987_8_gram32_run : box11987_8_gram31_left.bind (run row11987Orientation.signs 0 0x0) = box11987_8_gram31_left :=
  run_from_zero row11987Orientation.signs 0 box11987_8_gram31_left

private def box11987_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram31_left 0 0 0 7 (50563328718123) false).map Grid.toRows)
private def box11987_8_gram32_left : Option (Grid 12) := box11987_8_gram32_leftRows.map Grid.ofRows
private theorem box11987_8_gram32_left_eq : splitChild? row11987Orientation.signs box11987_8_gram31_left 0 0 0 7 (50563328718123) false = box11987_8_gram32_left := by decide +kernel

private def box11987_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram31_left 0 0 0 7 (50563328718123) true).map Grid.toRows)
private def box11987_8_gram32_right : Option (Grid 12) := box11987_8_gram32_rightRows.map Grid.ofRows
private theorem box11987_8_gram32_right_eq : splitChild? row11987Orientation.signs box11987_8_gram31_left 0 0 0 7 (50563328718123) true = box11987_8_gram32_right := by decide +kernel

private def box11987_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram32_left.bind (run row11987Orientation.signs 5 0x54ba53a840715480b470))).map Grid.toRows)
private def box11987_8_gram33_run0 : Option (Grid 12) := box11987_8_gram33_run0Rows.map Grid.ofRows
private theorem box11987_8_gram33_run0_eq : (box11987_8_gram32_left.bind (run row11987Orientation.signs 5 0x54ba53a840715480b470)) = box11987_8_gram33_run0 := by decide +kernel

private theorem box11987_8_gram33_run : box11987_8_gram32_left.bind (run row11987Orientation.signs 5 0x54ba53a840715480b470) = box11987_8_gram33_run0 :=
  box11987_8_gram33_run0_eq

private def box11987_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram33_run0 0 0 0 5 (131461696470927) false).map Grid.toRows)
private def box11987_8_gram33_left : Option (Grid 12) := box11987_8_gram33_leftRows.map Grid.ofRows
private theorem box11987_8_gram33_left_eq : splitChild? row11987Orientation.signs box11987_8_gram33_run0 0 0 0 5 (131461696470927) false = box11987_8_gram33_left := by decide +kernel

private def box11987_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram33_run0 0 0 0 5 (131461696470927) true).map Grid.toRows)
private def box11987_8_gram33_right : Option (Grid 12) := box11987_8_gram33_rightRows.map Grid.ofRows
private theorem box11987_8_gram33_right_eq : splitChild? row11987Orientation.signs box11987_8_gram33_run0 0 0 0 5 (131461696470927) true = box11987_8_gram33_right := by decide +kernel

private def box11987_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram33_left.bind (run row11987Orientation.signs 7 0x4310437540755374547043707450))).map Grid.toRows)
private def box11987_8_gram34_run0 : Option (Grid 12) := box11987_8_gram34_run0Rows.map Grid.ofRows
private theorem box11987_8_gram34_run0_eq : (box11987_8_gram33_left.bind (run row11987Orientation.signs 7 0x4310437540755374547043707450)) = box11987_8_gram34_run0 := by decide +kernel

private theorem box11987_8_gram34_run : box11987_8_gram33_left.bind (run row11987Orientation.signs 7 0x4310437540755374547043707450) = box11987_8_gram34_run0 :=
  box11987_8_gram34_run0_eq

def box11987_8_gram34 : Tree 12 := .close 7 0x4310437540755374547043707450
private theorem box11987_8_gram34_checked : box11987_8_gram34.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box11987_8_gram34_run (by decide +kernel)

private def box11987_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram33_right.bind (run row11987Orientation.signs 32 0x706460527642407176b065b06470427060b8649842b68694b054718360b24071b25186b076b0b480847064702170b85084508730b13074ba54ba51b8b27681b580b5b375b1a451746074b054a1837183518376b0b480548084708170b8508450813053a8a3b780b5b085a875b375b054875360525480b47084705340))).map Grid.toRows)
private def box11987_8_gram35_run0 : Option (Grid 12) := box11987_8_gram35_run0Rows.map Grid.ofRows
private theorem box11987_8_gram35_run0_eq : (box11987_8_gram33_right.bind (run row11987Orientation.signs 32 0x706460527642407176b065b06470427060b8649842b68694b054718360b24071b25186b076b0b480847064702170b85084508730b13074ba54ba51b8b27681b580b5b375b1a451746074b054a1837183518376b0b480548084708170b8508450813053a8a3b780b5b085a875b375b054875360525480b47084705340)) = box11987_8_gram35_run0 := by decide +kernel

private def box11987_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram35_run0.bind (run row11987Orientation.signs 30 0x706460527642407176b065b06470427060b8649842b68694b054718360b24071b25186b076b0b480847064702170b85084508730b13074ba54ba51b8))).map Grid.toRows)
private def box11987_8_gram35_run32 : Option (Grid 12) := box11987_8_gram35_run32Rows.map Grid.ofRows
private theorem box11987_8_gram35_run32_eq : (box11987_8_gram35_run0.bind (run row11987Orientation.signs 30 0x706460527642407176b065b06470427060b8649842b68694b054718360b24071b25186b076b0b480847064702170b85084508730b13074ba54ba51b8)) = box11987_8_gram35_run32 := by decide +kernel

private theorem box11987_8_gram35_run : box11987_8_gram33_right.bind (run row11987Orientation.signs 62 0x706460527642407176b065b06470427060b8649842b68694b054718360b24071b25186b076b0b480847064702170b85084508730b13074ba54ba51b8b27681b580b5b375b1a451746074b054a1837183518376b0b480548084708170b8508450813053a8a3b780b5b085a875b375b054875360525480b47084705340) = box11987_8_gram35_run32 :=
  run_from_eq row11987Orientation.signs 32 30 0x706460527642407176b065b06470427060b8649842b68694b054718360b24071b25186b076b0b480847064702170b85084508730b13074ba54ba51b8b27681b580b5b375b1a451746074b054a1837183518376b0b480548084708170b8508450813053a8a3b780b5b085a875b375b054875360525480b47084705340 box11987_8_gram35_run0_eq (box11987_8_gram35_run32_eq)

def box11987_8_gram35 : Tree 12 := .close 62 0x706460527642407176b065b06470427060b8649842b68694b054718360b24071b25186b076b0b480847064702170b85084508730b13074ba54ba51b8b27681b580b5b375b1a451746074b054a1837183518376b0b480548084708170b8508450813053a8a3b780b5b085a875b375b054875360525480b47084705340
private theorem box11987_8_gram35_checked : box11987_8_gram35.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box11987_8_gram35_run (by decide +kernel)

def box11987_8_gram33 : Tree 12 := .split 5 0x54ba53a840715480b470 0 5 (131461696470927) box11987_8_gram34 box11987_8_gram35
private theorem box11987_8_gram33_checked : box11987_8_gram33.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box11987_8_gram33_run box11987_8_gram33_left_eq box11987_8_gram33_right_eq box11987_8_gram34_checked box11987_8_gram35_checked

private def box11987_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram32_right.bind (run row11987Orientation.signs 9 0xb276b0545480b47084706072407171307620))).map Grid.toRows)
private def box11987_8_gram36_run0 : Option (Grid 12) := box11987_8_gram36_run0Rows.map Grid.ofRows
private theorem box11987_8_gram36_run0_eq : (box11987_8_gram32_right.bind (run row11987Orientation.signs 9 0xb276b0545480b47084706072407171307620)) = box11987_8_gram36_run0 := by decide +kernel

private theorem box11987_8_gram36_run : box11987_8_gram32_right.bind (run row11987Orientation.signs 9 0xb276b0545480b47084706072407171307620) = box11987_8_gram36_run0 :=
  box11987_8_gram36_run0_eq

private def box11987_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram36_run0 0 0 0 5 (131461696470927) false).map Grid.toRows)
private def box11987_8_gram36_left : Option (Grid 12) := box11987_8_gram36_leftRows.map Grid.ofRows
private theorem box11987_8_gram36_left_eq : splitChild? row11987Orientation.signs box11987_8_gram36_run0 0 0 0 5 (131461696470927) false = box11987_8_gram36_left := by decide +kernel

private def box11987_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram36_run0 0 0 0 5 (131461696470927) true).map Grid.toRows)
private def box11987_8_gram36_right : Option (Grid 12) := box11987_8_gram36_rightRows.map Grid.ofRows
private theorem box11987_8_gram36_right_eq : splitChild? row11987Orientation.signs box11987_8_gram36_run0 0 0 0 5 (131461696470927) true = box11987_8_gram36_right := by decide +kernel

private def box11987_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram36_left.bind (run row11987Orientation.signs 12 0x76b2b850b250b27687b580b5b05476b2b850b450b25054ba))).map Grid.toRows)
private def box11987_8_gram37_run0 : Option (Grid 12) := box11987_8_gram37_run0Rows.map Grid.ofRows
private theorem box11987_8_gram37_run0_eq : (box11987_8_gram36_left.bind (run row11987Orientation.signs 12 0x76b2b850b250b27687b580b5b05476b2b850b450b25054ba)) = box11987_8_gram37_run0 := by decide +kernel

private theorem box11987_8_gram37_run : box11987_8_gram36_left.bind (run row11987Orientation.signs 12 0x76b2b850b250b27687b580b5b05476b2b850b450b25054ba) = box11987_8_gram37_run0 :=
  box11987_8_gram37_run0_eq

private def box11987_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram37_run0 0 0 0 7 (62567873278224) false).map Grid.toRows)
private def box11987_8_gram37_left : Option (Grid 12) := box11987_8_gram37_leftRows.map Grid.ofRows
private theorem box11987_8_gram37_left_eq : splitChild? row11987Orientation.signs box11987_8_gram37_run0 0 0 0 7 (62567873278224) false = box11987_8_gram37_left := by decide +kernel

private def box11987_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram37_run0 0 0 0 7 (62567873278224) true).map Grid.toRows)
private def box11987_8_gram37_right : Option (Grid 12) := box11987_8_gram37_rightRows.map Grid.ofRows
private theorem box11987_8_gram37_right_eq : splitChild? row11987Orientation.signs box11987_8_gram37_run0 0 0 0 7 (62567873278224) true = box11987_8_gram37_right := by decide +kernel

private def box11987_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram37_left.bind (run row11987Orientation.signs 25 0x5042427140715470217074507250713042b6b285b47550748254705442714071823184706470547081702170745072507130))).map Grid.toRows)
private def box11987_8_gram38_run0 : Option (Grid 12) := box11987_8_gram38_run0Rows.map Grid.ofRows
private theorem box11987_8_gram38_run0_eq : (box11987_8_gram37_left.bind (run row11987Orientation.signs 25 0x5042427140715470217074507250713042b6b285b47550748254705442714071823184706470547081702170745072507130)) = box11987_8_gram38_run0 := by decide +kernel

private theorem box11987_8_gram38_run : box11987_8_gram37_left.bind (run row11987Orientation.signs 25 0x5042427140715470217074507250713042b6b285b47550748254705442714071823184706470547081702170745072507130) = box11987_8_gram38_run0 :=
  box11987_8_gram38_run0_eq

def box11987_8_gram38 : Tree 12 := .close 25 0x5042427140715470217074507250713042b6b285b47550748254705442714071823184706470547081702170745072507130
private theorem box11987_8_gram38_checked : box11987_8_gram38.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box11987_8_gram38_run (by decide +kernel)

private def box11987_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram37_right.bind (run row11987Orientation.signs 32 0xb296b985b285825482a3924342719580437032702170b850a250a3b7a0b742b67285b375938490848254b0545480b4708470845082505340431095a853a8a87590a4a0748073427140716470437087507130))).map Grid.toRows)
private def box11987_8_gram39_run0 : Option (Grid 12) := box11987_8_gram39_run0Rows.map Grid.ofRows
private theorem box11987_8_gram39_run0_eq : (box11987_8_gram37_right.bind (run row11987Orientation.signs 32 0xb296b985b285825482a3924342719580437032702170b850a250a3b7a0b742b67285b375938490848254b0545480b4708470845082505340431095a853a8a87590a4a0748073427140716470437087507130)) = box11987_8_gram39_run0 := by decide +kernel

private def box11987_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram39_run0.bind (run row11987Orientation.signs 9 0xb296b985b285825482a39243427195804370))).map Grid.toRows)
private def box11987_8_gram39_run32 : Option (Grid 12) := box11987_8_gram39_run32Rows.map Grid.ofRows
private theorem box11987_8_gram39_run32_eq : (box11987_8_gram39_run0.bind (run row11987Orientation.signs 9 0xb296b985b285825482a39243427195804370)) = box11987_8_gram39_run32 := by decide +kernel

private theorem box11987_8_gram39_run : box11987_8_gram37_right.bind (run row11987Orientation.signs 41 0xb296b985b285825482a3924342719580437032702170b850a250a3b7a0b742b67285b375938490848254b0545480b4708470845082505340431095a853a8a87590a4a0748073427140716470437087507130) = box11987_8_gram39_run32 :=
  run_from_eq row11987Orientation.signs 32 9 0xb296b985b285825482a3924342719580437032702170b850a250a3b7a0b742b67285b375938490848254b0545480b4708470845082505340431095a853a8a87590a4a0748073427140716470437087507130 box11987_8_gram39_run0_eq (box11987_8_gram39_run32_eq)

def box11987_8_gram39 : Tree 12 := .close 41 0xb296b985b285825482a3924342719580437032702170b850a250a3b7a0b742b67285b375938490848254b0545480b4708470845082505340431095a853a8a87590a4a0748073427140716470437087507130
private theorem box11987_8_gram39_checked : box11987_8_gram39.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box11987_8_gram39_run (by decide +kernel)

def box11987_8_gram37 : Tree 12 := .split 12 0x76b2b850b250b27687b580b5b05476b2b850b450b25054ba 0 7 (62567873278224) box11987_8_gram38 box11987_8_gram39
private theorem box11987_8_gram37_checked : box11987_8_gram37.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box11987_8_gram37_run box11987_8_gram37_left_eq box11987_8_gram37_right_eq box11987_8_gram38_checked box11987_8_gram39_checked

private def box11987_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram36_right.bind (run row11987Orientation.signs 32 0x542054ba409842b690b6b27680b5b285b9a46074b05460b24071904176b082b074a0b4805480847064708450b250713080b570a5b085a085b875b075a07576b260528750b250))).map Grid.toRows)
private def box11987_8_gram40_run0 : Option (Grid 12) := box11987_8_gram40_run0Rows.map Grid.ofRows
private theorem box11987_8_gram40_run0_eq : (box11987_8_gram36_right.bind (run row11987Orientation.signs 32 0x542054ba409842b690b6b27680b5b285b9a46074b05460b24071904176b082b074a0b4805480847064708450b250713080b570a5b085a085b875b075a07576b260528750b250)) = box11987_8_gram40_run0 := by decide +kernel

private def box11987_8_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram40_run0.bind (run row11987Orientation.signs 3 0x542054ba4098))).map Grid.toRows)
private def box11987_8_gram40_run32 : Option (Grid 12) := box11987_8_gram40_run32Rows.map Grid.ofRows
private theorem box11987_8_gram40_run32_eq : (box11987_8_gram40_run0.bind (run row11987Orientation.signs 3 0x542054ba4098)) = box11987_8_gram40_run32 := by decide +kernel

private theorem box11987_8_gram40_run : box11987_8_gram36_right.bind (run row11987Orientation.signs 35 0x542054ba409842b690b6b27680b5b285b9a46074b05460b24071904176b082b074a0b4805480847064708450b250713080b570a5b085a085b875b075a07576b260528750b250) = box11987_8_gram40_run32 :=
  run_from_eq row11987Orientation.signs 32 3 0x542054ba409842b690b6b27680b5b285b9a46074b05460b24071904176b082b074a0b4805480847064708450b250713080b570a5b085a085b875b075a07576b260528750b250 box11987_8_gram40_run0_eq (box11987_8_gram40_run32_eq)

def box11987_8_gram40 : Tree 12 := .close 35 0x542054ba409842b690b6b27680b5b285b9a46074b05460b24071904176b082b074a0b4805480847064708450b250713080b570a5b085a085b875b075a07576b260528750b250
private theorem box11987_8_gram40_checked : box11987_8_gram40.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box11987_8_gram40_run (by decide +kernel)

def box11987_8_gram36 : Tree 12 := .split 9 0xb276b0545480b47084706072407171307620 0 5 (131461696470927) box11987_8_gram37 box11987_8_gram40
private theorem box11987_8_gram36_checked : box11987_8_gram36.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram32_right = true :=
  Tree.checkToFrom_split_eq box11987_8_gram36_run box11987_8_gram36_left_eq box11987_8_gram36_right_eq box11987_8_gram37_checked box11987_8_gram40_checked

def box11987_8_gram32 : Tree 12 := .split 0 0x0 0 7 (50563328718123) box11987_8_gram33 box11987_8_gram36
private theorem box11987_8_gram32_checked : box11987_8_gram32.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box11987_8_gram32_run box11987_8_gram32_left_eq box11987_8_gram32_right_eq box11987_8_gram33_checked box11987_8_gram36_checked

private def box11987_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram31_right.bind (run row11987Orientation.signs 3 0x513053878750))).map Grid.toRows)
private def box11987_8_gram41_run0 : Option (Grid 12) := box11987_8_gram41_run0Rows.map Grid.ofRows
private theorem box11987_8_gram41_run0_eq : (box11987_8_gram31_right.bind (run row11987Orientation.signs 3 0x513053878750)) = box11987_8_gram41_run0 := by decide +kernel

private theorem box11987_8_gram41_run : box11987_8_gram31_right.bind (run row11987Orientation.signs 3 0x513053878750) = box11987_8_gram41_run0 :=
  box11987_8_gram41_run0_eq

def box11987_8_gram41 : Tree 12 := .close 3 0x513053878750
private theorem box11987_8_gram41_checked : box11987_8_gram41.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box11987_8_gram41_run (by decide +kernel)

def box11987_8_gram31 : Tree 12 := .split 3 0x421040712170 0 5 (149617984127903) box11987_8_gram32 box11987_8_gram41
private theorem box11987_8_gram31_checked : box11987_8_gram31.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box11987_8_gram31_run box11987_8_gram31_left_eq box11987_8_gram31_right_eq box11987_8_gram32_checked box11987_8_gram41_checked

private def box11987_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram30_right.bind (run row11987Orientation.signs 32 0x90a4a980b27690a476b2a980b28590a482a3a980847090a480734071a9803270a2507130a0b7b27670a550b8b07590a480734071a980713050b870a5b07590a48073407176b050b895a853a8a0b770a5b875a875b075607250728750))).map Grid.toRows)
private def box11987_8_gram42_run0 : Option (Grid 12) := box11987_8_gram42_run0Rows.map Grid.ofRows
private theorem box11987_8_gram42_run0_eq : (box11987_8_gram30_right.bind (run row11987Orientation.signs 32 0x90a4a980b27690a476b2a980b28590a482a3a980847090a480734071a9803270a2507130a0b7b27670a550b8b07590a480734071a980713050b870a5b07590a48073407176b050b895a853a8a0b770a5b875a875b075607250728750)) = box11987_8_gram42_run0 := by decide +kernel

private def box11987_8_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram42_run0.bind (run row11987Orientation.signs 14 0x90a4a980b27690a476b2a980b28590a482a3a980847090a480734071))).map Grid.toRows)
private def box11987_8_gram42_run32 : Option (Grid 12) := box11987_8_gram42_run32Rows.map Grid.ofRows
private theorem box11987_8_gram42_run32_eq : (box11987_8_gram42_run0.bind (run row11987Orientation.signs 14 0x90a4a980b27690a476b2a980b28590a482a3a980847090a480734071)) = box11987_8_gram42_run32 := by decide +kernel

private theorem box11987_8_gram42_run : box11987_8_gram30_right.bind (run row11987Orientation.signs 46 0x90a4a980b27690a476b2a980b28590a482a3a980847090a480734071a9803270a2507130a0b7b27670a550b8b07590a480734071a980713050b870a5b07590a48073407176b050b895a853a8a0b770a5b875a875b075607250728750) = box11987_8_gram42_run32 :=
  run_from_eq row11987Orientation.signs 32 14 0x90a4a980b27690a476b2a980b28590a482a3a980847090a480734071a9803270a2507130a0b7b27670a550b8b07590a480734071a980713050b870a5b07590a48073407176b050b895a853a8a0b770a5b875a875b075607250728750 box11987_8_gram42_run0_eq (box11987_8_gram42_run32_eq)

private def box11987_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram42_run32 0 0 0 5 (128998003194290) false).map Grid.toRows)
private def box11987_8_gram42_left : Option (Grid 12) := box11987_8_gram42_leftRows.map Grid.ofRows
private theorem box11987_8_gram42_left_eq : splitChild? row11987Orientation.signs box11987_8_gram42_run32 0 0 0 5 (128998003194290) false = box11987_8_gram42_left := by decide +kernel

private def box11987_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram42_run32 0 0 0 5 (128998003194290) true).map Grid.toRows)
private def box11987_8_gram42_right : Option (Grid 12) := box11987_8_gram42_rightRows.map Grid.ofRows
private theorem box11987_8_gram42_right_eq : splitChild? row11987Orientation.signs box11987_8_gram42_run32 0 0 0 5 (128998003194290) true = box11987_8_gram42_right := by decide +kernel

private def box11987_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram42_left.bind (run row11987Orientation.signs 26 0x7410409890b6b9856074807376b260b2407195806470713084ba74bab27670a5b2857285b075908476b260b2b4808450b2508250))).map Grid.toRows)
private def box11987_8_gram43_run0 : Option (Grid 12) := box11987_8_gram43_run0Rows.map Grid.ofRows
private theorem box11987_8_gram43_run0_eq : (box11987_8_gram42_left.bind (run row11987Orientation.signs 26 0x7410409890b6b9856074807376b260b2407195806470713084ba74bab27670a5b2857285b075908476b260b2b4808450b2508250)) = box11987_8_gram43_run0 := by decide +kernel

private theorem box11987_8_gram43_run : box11987_8_gram42_left.bind (run row11987Orientation.signs 26 0x7410409890b6b9856074807376b260b2407195806470713084ba74bab27670a5b2857285b075908476b260b2b4808450b2508250) = box11987_8_gram43_run0 :=
  box11987_8_gram43_run0_eq

def box11987_8_gram43 : Tree 12 := .close 26 0x7410409890b6b9856074807376b260b2407195806470713084ba74bab27670a5b2857285b075908476b260b2b4808450b2508250
private theorem box11987_8_gram43_checked : box11987_8_gram43.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram42_left = true :=
  Tree.checkToFrom_close_eq box11987_8_gram43_run (by decide +kernel)

private def box11987_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram42_right.bind (run row11987Orientation.signs 1 0x7350))).map Grid.toRows)
private def box11987_8_gram44_run0 : Option (Grid 12) := box11987_8_gram44_run0Rows.map Grid.ofRows
private theorem box11987_8_gram44_run0_eq : (box11987_8_gram42_right.bind (run row11987Orientation.signs 1 0x7350)) = box11987_8_gram44_run0 := by decide +kernel

private theorem box11987_8_gram44_run : box11987_8_gram42_right.bind (run row11987Orientation.signs 1 0x7350) = box11987_8_gram44_run0 :=
  box11987_8_gram44_run0_eq

def box11987_8_gram44 : Tree 12 := .close 1 0x7350
private theorem box11987_8_gram44_checked : box11987_8_gram44.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box11987_8_gram44_run (by decide +kernel)

def box11987_8_gram42 : Tree 12 := .split 46 0x90a4a980b27690a476b2a980b28590a482a3a980847090a480734071a9803270a2507130a0b7b27670a550b8b07590a480734071a980713050b870a5b07590a48073407176b050b895a853a8a0b770a5b875a875b075607250728750 0 5 (128998003194290) box11987_8_gram43 box11987_8_gram44
private theorem box11987_8_gram42_checked : box11987_8_gram42.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box11987_8_gram42_run box11987_8_gram42_left_eq box11987_8_gram42_right_eq box11987_8_gram43_checked box11987_8_gram44_checked

def box11987_8_gram30 : Tree 12 := .split 6 0xb085a085b875b07560528750 0 7 (74572417838325) box11987_8_gram31 box11987_8_gram42
theorem box11987_8_gram30_checked : box11987_8_gram30.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box11987_8_gram30_run box11987_8_gram30_left_eq box11987_8_gram30_right_eq box11987_8_gram31_checked box11987_8_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
