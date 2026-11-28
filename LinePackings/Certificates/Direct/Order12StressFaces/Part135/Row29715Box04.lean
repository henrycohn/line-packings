module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29715 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29715_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29715Pattern row29715Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box29715_4_start : Option (Grid 12) := box29715_4_startRows.map Grid.ofRows
private theorem box29715_4_start_eq : (some (angleStart row29715Pattern row29715Cuts (205635062673177, 206004498580110))) = box29715_4_start := by decide +kernel

private def box29715_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_start.bind (run row29715Orientation.signs 6 0x21303210948673a5a4702130))).map Grid.toRows)
private def box29715_4_gram0_run0 : Option (Grid 12) := box29715_4_gram0_run0Rows.map Grid.ofRows
private theorem box29715_4_gram0_run0_eq : (box29715_4_start.bind (run row29715Orientation.signs 6 0x21303210948673a5a4702130)) = box29715_4_gram0_run0 := by decide +kernel

private theorem box29715_4_gram0_run : box29715_4_start.bind (run row29715Orientation.signs 6 0x21303210948673a5a4702130) = box29715_4_gram0_run0 :=
  box29715_4_gram0_run0_eq

private def box29715_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_4_gram0_run0 0 0 2 4 (-109576446676026) false).map Grid.toRows)
private def box29715_4_gram0_left : Option (Grid 12) := box29715_4_gram0_leftRows.map Grid.ofRows
private theorem box29715_4_gram0_left_eq : splitChild? row29715Orientation.signs box29715_4_gram0_run0 0 0 2 4 (-109576446676026) false = box29715_4_gram0_left := by decide +kernel

private def box29715_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_4_gram0_run0 0 0 2 4 (-109576446676026) true).map Grid.toRows)
private def box29715_4_gram0_right : Option (Grid 12) := box29715_4_gram0_rightRows.map Grid.ofRows
private theorem box29715_4_gram0_right_eq : splitChild? row29715Orientation.signs box29715_4_gram0_run0 0 0 2 4 (-109576446676026) true = box29715_4_gram0_right := by decide +kernel

private theorem box29715_4_gram1_run : box29715_4_gram0_left.bind (run row29715Orientation.signs 0 0x0) = box29715_4_gram0_left :=
  run_from_zero row29715Orientation.signs 0 box29715_4_gram0_left

private def box29715_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_4_gram0_left 0 0 1 2 (79255968007871) false).map Grid.toRows)
private def box29715_4_gram1_left : Option (Grid 12) := box29715_4_gram1_leftRows.map Grid.ofRows
private theorem box29715_4_gram1_left_eq : splitChild? row29715Orientation.signs box29715_4_gram0_left 0 0 1 2 (79255968007871) false = box29715_4_gram1_left := by decide +kernel

private def box29715_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_4_gram0_left 0 0 1 2 (79255968007871) true).map Grid.toRows)
private def box29715_4_gram1_right : Option (Grid 12) := box29715_4_gram1_rightRows.map Grid.ofRows
private theorem box29715_4_gram1_right_eq : splitChild? row29715Orientation.signs box29715_4_gram0_left 0 0 1 2 (79255968007871) true = box29715_4_gram1_right := by decide +kernel

private def box29715_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram1_left.bind (run row29715Orientation.signs 1 0x4251))).map Grid.toRows)
private def box29715_4_gram2_run0 : Option (Grid 12) := box29715_4_gram2_run0Rows.map Grid.ofRows
private theorem box29715_4_gram2_run0_eq : (box29715_4_gram1_left.bind (run row29715Orientation.signs 1 0x4251)) = box29715_4_gram2_run0 := by decide +kernel

private theorem box29715_4_gram2_run : box29715_4_gram1_left.bind (run row29715Orientation.signs 1 0x4251) = box29715_4_gram2_run0 :=
  box29715_4_gram2_run0_eq

private def box29715_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_4_gram2_run0 0 0 2 4 (-143642922516956) false).map Grid.toRows)
private def box29715_4_gram2_left : Option (Grid 12) := box29715_4_gram2_leftRows.map Grid.ofRows
private theorem box29715_4_gram2_left_eq : splitChild? row29715Orientation.signs box29715_4_gram2_run0 0 0 2 4 (-143642922516956) false = box29715_4_gram2_left := by decide +kernel

private def box29715_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_4_gram2_run0 0 0 2 4 (-143642922516956) true).map Grid.toRows)
private def box29715_4_gram2_right : Option (Grid 12) := box29715_4_gram2_rightRows.map Grid.ofRows
private theorem box29715_4_gram2_right_eq : splitChild? row29715Orientation.signs box29715_4_gram2_run0 0 0 2 4 (-143642922516956) true = box29715_4_gram2_right := by decide +kernel

private def box29715_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram2_left.bind (run row29715Orientation.signs 5 0x9784a874874261426042))).map Grid.toRows)
private def box29715_4_gram3_run0 : Option (Grid 12) := box29715_4_gram3_run0Rows.map Grid.ofRows
private theorem box29715_4_gram3_run0_eq : (box29715_4_gram2_left.bind (run row29715Orientation.signs 5 0x9784a874874261426042)) = box29715_4_gram3_run0 := by decide +kernel

private theorem box29715_4_gram3_run : box29715_4_gram2_left.bind (run row29715Orientation.signs 5 0x9784a874874261426042) = box29715_4_gram3_run0 :=
  box29715_4_gram3_run0_eq

private def box29715_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_4_gram3_run0 0 0 1 2 (49119761122778) false).map Grid.toRows)
private def box29715_4_gram3_left : Option (Grid 12) := box29715_4_gram3_leftRows.map Grid.ofRows
private theorem box29715_4_gram3_left_eq : splitChild? row29715Orientation.signs box29715_4_gram3_run0 0 0 1 2 (49119761122778) false = box29715_4_gram3_left := by decide +kernel

private def box29715_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_4_gram3_run0 0 0 1 2 (49119761122778) true).map Grid.toRows)
private def box29715_4_gram3_right : Option (Grid 12) := box29715_4_gram3_rightRows.map Grid.ofRows
private theorem box29715_4_gram3_right_eq : splitChild? row29715Orientation.signs box29715_4_gram3_run0 0 0 1 2 (49119761122778) true = box29715_4_gram3_right := by decide +kernel

private def box29715_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram3_left.bind (run row29715Orientation.signs 32 0xb397b387839697867386b365b8a3b793768386738763769263927382a87292b1b891879197819281b7a0632097ba83ba73ba63978396a975a2753275b365b265b16581548573a2536192a872b06273527152615292b1b891b291b781978192815321b7a0632097ba73ba638752b6839673a532a5a275b365b265b1658154a253b06271526152b891b291b7819281b821952185215321b7a06310b0a8638752b6839673a5b265b1658154b7a3b062a952735271526152b891b2919281b82195218521b32153216310a8b952b6b365b265b165806481546152a942b891b2919281b8218521638752b6839673a532a5a8758154a253b29185215321b0216310a275b265b165768480747182857273526152874292814251524183213210))).map Grid.toRows)
private def box29715_4_gram4_run0 : Option (Grid 12) := box29715_4_gram4_run0Rows.map Grid.ofRows
private theorem box29715_4_gram4_run0_eq : (box29715_4_gram3_left.bind (run row29715Orientation.signs 32 0xb397b387839697867386b365b8a3b793768386738763769263927382a87292b1b891879197819281b7a0632097ba83ba73ba63978396a975a2753275b365b265b16581548573a2536192a872b06273527152615292b1b891b291b781978192815321b7a0632097ba73ba638752b6839673a532a5a275b365b265b1658154a253b06271526152b891b291b7819281b821952185215321b7a06310b0a8638752b6839673a5b265b1658154b7a3b062a952735271526152b891b2919281b82195218521b32153216310a8b952b6b365b265b165806481546152a942b891b2919281b8218521638752b6839673a532a5a8758154a253b29185215321b0216310a275b265b165768480747182857273526152874292814251524183213210)) = box29715_4_gram4_run0 := by decide +kernel

private def box29715_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram4_run0.bind (run row29715Orientation.signs 32 0xb397b387839697867386b365b8a3b793768386738763769263927382a87292b1b891879197819281b7a0632097ba83ba73ba63978396a975a2753275b365b265b16581548573a2536192a872b06273527152615292b1b891b291b781978192815321b7a0632097ba73ba638752b6839673a532a5a275b365b265b1658154a253b06271526152b891b291b7819281b821952185215321b7a06310b0a8638752b6839673a5b265b1658154b7a3b062a952735271526152b891b2919281b82195218521b32153216310a8b952b6b365b265b165806481546152a942b891))).map Grid.toRows)
private def box29715_4_gram4_run32 : Option (Grid 12) := box29715_4_gram4_run32Rows.map Grid.ofRows
private theorem box29715_4_gram4_run32_eq : (box29715_4_gram4_run0.bind (run row29715Orientation.signs 32 0xb397b387839697867386b365b8a3b793768386738763769263927382a87292b1b891879197819281b7a0632097ba83ba73ba63978396a975a2753275b365b265b16581548573a2536192a872b06273527152615292b1b891b291b781978192815321b7a0632097ba73ba638752b6839673a532a5a275b365b265b1658154a253b06271526152b891b291b7819281b821952185215321b7a06310b0a8638752b6839673a5b265b1658154b7a3b062a952735271526152b891b2919281b82195218521b32153216310a8b952b6b365b265b165806481546152a942b891)) = box29715_4_gram4_run32 := by decide +kernel

private def box29715_4_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram4_run32.bind (run row29715Orientation.signs 32 0xb397b387839697867386b365b8a3b793768386738763769263927382a87292b1b891879197819281b7a0632097ba83ba73ba63978396a975a2753275b365b265b16581548573a2536192a872b06273527152615292b1b891b291b781978192815321b7a0632097ba73ba638752b6839673a532a5a275b365b265b1658154a253b06271526152b891b291b7819281b821952185215321b7a06310b0a8))).map Grid.toRows)
private def box29715_4_gram4_run64 : Option (Grid 12) := box29715_4_gram4_run64Rows.map Grid.ofRows
private theorem box29715_4_gram4_run64_eq : (box29715_4_gram4_run32.bind (run row29715Orientation.signs 32 0xb397b387839697867386b365b8a3b793768386738763769263927382a87292b1b891879197819281b7a0632097ba83ba73ba63978396a975a2753275b365b265b16581548573a2536192a872b06273527152615292b1b891b291b781978192815321b7a0632097ba73ba638752b6839673a532a5a275b365b265b1658154a253b06271526152b891b291b7819281b821952185215321b7a06310b0a8)) = box29715_4_gram4_run64 := by decide +kernel

private def box29715_4_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram4_run64.bind (run row29715Orientation.signs 32 0xb397b387839697867386b365b8a3b793768386738763769263927382a87292b1b891879197819281b7a0632097ba83ba73ba63978396a975a2753275b365b265b16581548573a2536192a872b06273527152615292b1b891b291b781))).map Grid.toRows)
private def box29715_4_gram4_run96 : Option (Grid 12) := box29715_4_gram4_run96Rows.map Grid.ofRows
private theorem box29715_4_gram4_run96_eq : (box29715_4_gram4_run64.bind (run row29715Orientation.signs 32 0xb397b387839697867386b365b8a3b793768386738763769263927382a87292b1b891879197819281b7a0632097ba83ba73ba63978396a975a2753275b365b265b16581548573a2536192a872b06273527152615292b1b891b291b781)) = box29715_4_gram4_run96 := by decide +kernel

private def box29715_4_gram4_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram4_run96.bind (run row29715Orientation.signs 14 0xb397b387839697867386b365b8a3b793768386738763769263927382))).map Grid.toRows)
private def box29715_4_gram4_run128 : Option (Grid 12) := box29715_4_gram4_run128Rows.map Grid.ofRows
private theorem box29715_4_gram4_run128_eq : (box29715_4_gram4_run96.bind (run row29715Orientation.signs 14 0xb397b387839697867386b365b8a3b793768386738763769263927382)) = box29715_4_gram4_run128 := by decide +kernel

private theorem box29715_4_gram4_run : box29715_4_gram3_left.bind (run row29715Orientation.signs 142 0xb397b387839697867386b365b8a3b793768386738763769263927382a87292b1b891879197819281b7a0632097ba83ba73ba63978396a975a2753275b365b265b16581548573a2536192a872b06273527152615292b1b891b291b781978192815321b7a0632097ba73ba638752b6839673a532a5a275b365b265b1658154a253b06271526152b891b291b7819281b821952185215321b7a06310b0a8638752b6839673a5b265b1658154b7a3b062a952735271526152b891b2919281b82195218521b32153216310a8b952b6b365b265b165806481546152a942b891b2919281b8218521638752b6839673a532a5a8758154a253b29185215321b0216310a275b265b165768480747182857273526152874292814251524183213210) = box29715_4_gram4_run128 :=
  run_from_eq row29715Orientation.signs 32 110 0xb397b387839697867386b365b8a3b793768386738763769263927382a87292b1b891879197819281b7a0632097ba83ba73ba63978396a975a2753275b365b265b16581548573a2536192a872b06273527152615292b1b891b291b781978192815321b7a0632097ba73ba638752b6839673a532a5a275b365b265b1658154a253b06271526152b891b291b7819281b821952185215321b7a06310b0a8638752b6839673a5b265b1658154b7a3b062a952735271526152b891b2919281b82195218521b32153216310a8b952b6b365b265b165806481546152a942b891b2919281b8218521638752b6839673a532a5a8758154a253b29185215321b0216310a275b265b165768480747182857273526152874292814251524183213210 box29715_4_gram4_run0_eq (run_from_eq row29715Orientation.signs 32 78 0xb397b387839697867386b365b8a3b793768386738763769263927382a87292b1b891879197819281b7a0632097ba83ba73ba63978396a975a2753275b365b265b16581548573a2536192a872b06273527152615292b1b891b291b781978192815321b7a0632097ba73ba638752b6839673a532a5a275b365b265b1658154a253b06271526152b891b291b7819281b821952185215321b7a06310b0a8638752b6839673a5b265b1658154b7a3b062a952735271526152b891b2919281b82195218521b32153216310a8b952b6b365b265b165806481546152a942b891 box29715_4_gram4_run32_eq (run_from_eq row29715Orientation.signs 32 46 0xb397b387839697867386b365b8a3b793768386738763769263927382a87292b1b891879197819281b7a0632097ba83ba73ba63978396a975a2753275b365b265b16581548573a2536192a872b06273527152615292b1b891b291b781978192815321b7a0632097ba73ba638752b6839673a532a5a275b365b265b1658154a253b06271526152b891b291b7819281b821952185215321b7a06310b0a8 box29715_4_gram4_run64_eq (run_from_eq row29715Orientation.signs 32 14 0xb397b387839697867386b365b8a3b793768386738763769263927382a87292b1b891879197819281b7a0632097ba83ba73ba63978396a975a2753275b365b265b16581548573a2536192a872b06273527152615292b1b891b291b781 box29715_4_gram4_run96_eq (box29715_4_gram4_run128_eq))))

def box29715_4_gram4 : Tree 12 := .close 142 0xb397b387839697867386b365b8a3b793768386738763769263927382a87292b1b891879197819281b7a0632097ba83ba73ba63978396a975a2753275b365b265b16581548573a2536192a872b06273527152615292b1b891b291b781978192815321b7a0632097ba73ba638752b6839673a532a5a275b365b265b1658154a253b06271526152b891b291b7819281b821952185215321b7a06310b0a8638752b6839673a5b265b1658154b7a3b062a952735271526152b891b2919281b82195218521b32153216310a8b952b6b365b265b165806481546152a942b891b2919281b8218521638752b6839673a532a5a8758154a253b29185215321b0216310a275b265b165768480747182857273526152874292814251524183213210
private theorem box29715_4_gram4_checked : box29715_4_gram4.checkToFrom row29715Orientation.signs (fun _ => false) box29715_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box29715_4_gram4_run (by decide +kernel)

private def box29715_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram3_right.bind (run row29715Orientation.signs 3 0x753252413210))).map Grid.toRows)
private def box29715_4_gram5_run0 : Option (Grid 12) := box29715_4_gram5_run0Rows.map Grid.ofRows
private theorem box29715_4_gram5_run0_eq : (box29715_4_gram3_right.bind (run row29715Orientation.signs 3 0x753252413210)) = box29715_4_gram5_run0 := by decide +kernel

private theorem box29715_4_gram5_run : box29715_4_gram3_right.bind (run row29715Orientation.signs 3 0x753252413210) = box29715_4_gram5_run0 :=
  box29715_4_gram5_run0_eq

def box29715_4_gram5 : Tree 12 := .close 3 0x753252413210
private theorem box29715_4_gram5_checked : box29715_4_gram5.checkToFrom row29715Orientation.signs (fun _ => false) box29715_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box29715_4_gram5_run (by decide +kernel)

def box29715_4_gram3 : Tree 12 := .split 5 0x9784a874874261426042 1 2 (49119761122778) box29715_4_gram4 box29715_4_gram5
private theorem box29715_4_gram3_checked : box29715_4_gram3.checkToFrom row29715Orientation.signs (fun _ => false) box29715_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box29715_4_gram3_run box29715_4_gram3_left_eq box29715_4_gram3_right_eq box29715_4_gram4_checked box29715_4_gram5_checked

private def box29715_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram2_right.bind (run row29715Orientation.signs 2 0x97848742))).map Grid.toRows)
private def box29715_4_gram6_run0 : Option (Grid 12) := box29715_4_gram6_run0Rows.map Grid.ofRows
private theorem box29715_4_gram6_run0_eq : (box29715_4_gram2_right.bind (run row29715Orientation.signs 2 0x97848742)) = box29715_4_gram6_run0 := by decide +kernel

private theorem box29715_4_gram6_run : box29715_4_gram2_right.bind (run row29715Orientation.signs 2 0x97848742) = box29715_4_gram6_run0 :=
  box29715_4_gram6_run0_eq

private def box29715_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_4_gram6_run0 0 0 1 2 (49119761122778) false).map Grid.toRows)
private def box29715_4_gram6_left : Option (Grid 12) := box29715_4_gram6_leftRows.map Grid.ofRows
private theorem box29715_4_gram6_left_eq : splitChild? row29715Orientation.signs box29715_4_gram6_run0 0 0 1 2 (49119761122778) false = box29715_4_gram6_left := by decide +kernel

private def box29715_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_4_gram6_run0 0 0 1 2 (49119761122778) true).map Grid.toRows)
private def box29715_4_gram6_right : Option (Grid 12) := box29715_4_gram6_rightRows.map Grid.ofRows
private theorem box29715_4_gram6_right_eq : splitChild? row29715Orientation.signs box29715_4_gram6_run0 0 0 1 2 (49119761122778) true = box29715_4_gram6_right := by decide +kernel

private def box29715_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram6_left.bind (run row29715Orientation.signs 12 0x715252b6b26552b6b26552b6b26552b66192b29192813210))).map Grid.toRows)
private def box29715_4_gram7_run0 : Option (Grid 12) := box29715_4_gram7_run0Rows.map Grid.ofRows
private theorem box29715_4_gram7_run0_eq : (box29715_4_gram6_left.bind (run row29715Orientation.signs 12 0x715252b6b26552b6b26552b6b26552b66192b29192813210)) = box29715_4_gram7_run0 := by decide +kernel

private theorem box29715_4_gram7_run : box29715_4_gram6_left.bind (run row29715Orientation.signs 12 0x715252b6b26552b6b26552b6b26552b66192b29192813210) = box29715_4_gram7_run0 :=
  box29715_4_gram7_run0_eq

private def box29715_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_4_gram7_run0 0 0 2 4 (-126609684596491) false).map Grid.toRows)
private def box29715_4_gram7_left : Option (Grid 12) := box29715_4_gram7_leftRows.map Grid.ofRows
private theorem box29715_4_gram7_left_eq : splitChild? row29715Orientation.signs box29715_4_gram7_run0 0 0 2 4 (-126609684596491) false = box29715_4_gram7_left := by decide +kernel

private def box29715_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_4_gram7_run0 0 0 2 4 (-126609684596491) true).map Grid.toRows)
private def box29715_4_gram7_right : Option (Grid 12) := box29715_4_gram7_rightRows.map Grid.ofRows
private theorem box29715_4_gram7_right_eq : splitChild? row29715Orientation.signs box29715_4_gram7_run0 0 0 2 4 (-126609684596491) true = box29715_4_gram7_right := by decide +kernel

private def box29715_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram7_left.bind (run row29715Orientation.signs 32 0xba93a983a8737382328183ba32ba83b9b3a8839673a5a275b365b26575848154b8a3a89385737382a872b891b291a9815321632083ba639852b6839673a532a5a275b365b265b1658154a2536192a872b891b291928185215321632083ba639752b673a532a5a275b365b265b165815497a3a2536192a8727352b891b291a98197819281852153216320a8b9639752b673a532a5a275b265b165815497a3a253a8727352a1526152a942b891b291b82185216321532152b673a532a5a275b265b165a2536152b291532152b6b265b16561926152b2919781928152b6b2657684817471828572874271426042))).map Grid.toRows)
private def box29715_4_gram8_run0 : Option (Grid 12) := box29715_4_gram8_run0Rows.map Grid.ofRows
private theorem box29715_4_gram8_run0_eq : (box29715_4_gram7_left.bind (run row29715Orientation.signs 32 0xba93a983a8737382328183ba32ba83b9b3a8839673a5a275b365b26575848154b8a3a89385737382a872b891b291a9815321632083ba639852b6839673a532a5a275b365b265b1658154a2536192a872b891b291928185215321632083ba639752b673a532a5a275b365b265b165815497a3a2536192a8727352b891b291a98197819281852153216320a8b9639752b673a532a5a275b265b165815497a3a253a8727352a1526152a942b891b291b82185216321532152b673a532a5a275b265b165a2536152b291532152b6b265b16561926152b2919781928152b6b2657684817471828572874271426042)) = box29715_4_gram8_run0 := by decide +kernel

private def box29715_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram8_run0.bind (run row29715Orientation.signs 32 0xba93a983a8737382328183ba32ba83b9b3a8839673a5a275b365b26575848154b8a3a89385737382a872b891b291a9815321632083ba639852b6839673a532a5a275b365b265b1658154a2536192a872b891b291928185215321632083ba639752b673a532a5a275b365b265b165815497a3a2536192a8727352b891b291a98197819281852153216320a8b9639752b673a532a5a275b265b165815497a3a253a8727352a1526152a942b891))).map Grid.toRows)
private def box29715_4_gram8_run32 : Option (Grid 12) := box29715_4_gram8_run32Rows.map Grid.ofRows
private theorem box29715_4_gram8_run32_eq : (box29715_4_gram8_run0.bind (run row29715Orientation.signs 32 0xba93a983a8737382328183ba32ba83b9b3a8839673a5a275b365b26575848154b8a3a89385737382a872b891b291a9815321632083ba639852b6839673a532a5a275b365b265b1658154a2536192a872b891b291928185215321632083ba639752b673a532a5a275b365b265b165815497a3a2536192a8727352b891b291a98197819281852153216320a8b9639752b673a532a5a275b265b165815497a3a253a8727352a1526152a942b891)) = box29715_4_gram8_run32 := by decide +kernel

private def box29715_4_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram8_run32.bind (run row29715Orientation.signs 32 0xba93a983a8737382328183ba32ba83b9b3a8839673a5a275b365b26575848154b8a3a89385737382a872b891b291a9815321632083ba639852b6839673a532a5a275b365b265b1658154a2536192a872b891b291928185215321632083ba639752b673a532a5a275b365b265))).map Grid.toRows)
private def box29715_4_gram8_run64 : Option (Grid 12) := box29715_4_gram8_run64Rows.map Grid.ofRows
private theorem box29715_4_gram8_run64_eq : (box29715_4_gram8_run32.bind (run row29715Orientation.signs 32 0xba93a983a8737382328183ba32ba83b9b3a8839673a5a275b365b26575848154b8a3a89385737382a872b891b291a9815321632083ba639852b6839673a532a5a275b365b265b1658154a2536192a872b891b291928185215321632083ba639752b673a532a5a275b365b265)) = box29715_4_gram8_run64 := by decide +kernel

private def box29715_4_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram8_run64.bind (run row29715Orientation.signs 22 0xba93a983a8737382328183ba32ba83b9b3a8839673a5a275b365b26575848154b8a3a89385737382a872b891))).map Grid.toRows)
private def box29715_4_gram8_run96 : Option (Grid 12) := box29715_4_gram8_run96Rows.map Grid.ofRows
private theorem box29715_4_gram8_run96_eq : (box29715_4_gram8_run64.bind (run row29715Orientation.signs 22 0xba93a983a8737382328183ba32ba83b9b3a8839673a5a275b365b26575848154b8a3a89385737382a872b891)) = box29715_4_gram8_run96 := by decide +kernel

private theorem box29715_4_gram8_run : box29715_4_gram7_left.bind (run row29715Orientation.signs 118 0xba93a983a8737382328183ba32ba83b9b3a8839673a5a275b365b26575848154b8a3a89385737382a872b891b291a9815321632083ba639852b6839673a532a5a275b365b265b1658154a2536192a872b891b291928185215321632083ba639752b673a532a5a275b365b265b165815497a3a2536192a8727352b891b291a98197819281852153216320a8b9639752b673a532a5a275b265b165815497a3a253a8727352a1526152a942b891b291b82185216321532152b673a532a5a275b265b165a2536152b291532152b6b265b16561926152b2919781928152b6b2657684817471828572874271426042) = box29715_4_gram8_run96 :=
  run_from_eq row29715Orientation.signs 32 86 0xba93a983a8737382328183ba32ba83b9b3a8839673a5a275b365b26575848154b8a3a89385737382a872b891b291a9815321632083ba639852b6839673a532a5a275b365b265b1658154a2536192a872b891b291928185215321632083ba639752b673a532a5a275b365b265b165815497a3a2536192a8727352b891b291a98197819281852153216320a8b9639752b673a532a5a275b265b165815497a3a253a8727352a1526152a942b891b291b82185216321532152b673a532a5a275b265b165a2536152b291532152b6b265b16561926152b2919781928152b6b2657684817471828572874271426042 box29715_4_gram8_run0_eq (run_from_eq row29715Orientation.signs 32 54 0xba93a983a8737382328183ba32ba83b9b3a8839673a5a275b365b26575848154b8a3a89385737382a872b891b291a9815321632083ba639852b6839673a532a5a275b365b265b1658154a2536192a872b891b291928185215321632083ba639752b673a532a5a275b365b265b165815497a3a2536192a8727352b891b291a98197819281852153216320a8b9639752b673a532a5a275b265b165815497a3a253a8727352a1526152a942b891 box29715_4_gram8_run32_eq (run_from_eq row29715Orientation.signs 32 22 0xba93a983a8737382328183ba32ba83b9b3a8839673a5a275b365b26575848154b8a3a89385737382a872b891b291a9815321632083ba639852b6839673a532a5a275b365b265b1658154a2536192a872b891b291928185215321632083ba639752b673a532a5a275b365b265 box29715_4_gram8_run64_eq (box29715_4_gram8_run96_eq)))

def box29715_4_gram8 : Tree 12 := .close 118 0xba93a983a8737382328183ba32ba83b9b3a8839673a5a275b365b26575848154b8a3a89385737382a872b891b291a9815321632083ba639852b6839673a532a5a275b365b265b1658154a2536192a872b891b291928185215321632083ba639752b673a532a5a275b365b265b165815497a3a2536192a8727352b891b291a98197819281852153216320a8b9639752b673a532a5a275b265b165815497a3a253a8727352a1526152a942b891b291b82185216321532152b673a532a5a275b265b165a2536152b291532152b6b265b16561926152b2919781928152b6b2657684817471828572874271426042
private theorem box29715_4_gram8_checked : box29715_4_gram8.checkToFrom row29715Orientation.signs (fun _ => false) box29715_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box29715_4_gram8_run (by decide +kernel)

private def box29715_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram7_right.bind (run row29715Orientation.signs 10 0xb2919281b265b165817471826152874271425241))).map Grid.toRows)
private def box29715_4_gram9_run0 : Option (Grid 12) := box29715_4_gram9_run0Rows.map Grid.ofRows
private theorem box29715_4_gram9_run0_eq : (box29715_4_gram7_right.bind (run row29715Orientation.signs 10 0xb2919281b265b165817471826152874271425241)) = box29715_4_gram9_run0 := by decide +kernel

private theorem box29715_4_gram9_run : box29715_4_gram7_right.bind (run row29715Orientation.signs 10 0xb2919281b265b165817471826152874271425241) = box29715_4_gram9_run0 :=
  box29715_4_gram9_run0_eq

def box29715_4_gram9 : Tree 12 := .close 10 0xb2919281b265b165817471826152874271425241
private theorem box29715_4_gram9_checked : box29715_4_gram9.checkToFrom row29715Orientation.signs (fun _ => false) box29715_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box29715_4_gram9_run (by decide +kernel)

def box29715_4_gram7 : Tree 12 := .split 12 0x715252b6b26552b6b26552b6b26552b66192b29192813210 2 4 (-126609684596491) box29715_4_gram8 box29715_4_gram9
private theorem box29715_4_gram7_checked : box29715_4_gram7.checkToFrom row29715Orientation.signs (fun _ => false) box29715_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box29715_4_gram7_run box29715_4_gram7_left_eq box29715_4_gram7_right_eq box29715_4_gram8_checked box29715_4_gram9_checked

private def box29715_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram6_right.bind (run row29715Orientation.signs 7 0x8043837243727352524143213210))).map Grid.toRows)
private def box29715_4_gram10_run0 : Option (Grid 12) := box29715_4_gram10_run0Rows.map Grid.ofRows
private theorem box29715_4_gram10_run0_eq : (box29715_4_gram6_right.bind (run row29715Orientation.signs 7 0x8043837243727352524143213210)) = box29715_4_gram10_run0 := by decide +kernel

private theorem box29715_4_gram10_run : box29715_4_gram6_right.bind (run row29715Orientation.signs 7 0x8043837243727352524143213210) = box29715_4_gram10_run0 :=
  box29715_4_gram10_run0_eq

def box29715_4_gram10 : Tree 12 := .close 7 0x8043837243727352524143213210
private theorem box29715_4_gram10_checked : box29715_4_gram10.checkToFrom row29715Orientation.signs (fun _ => false) box29715_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box29715_4_gram10_run (by decide +kernel)

def box29715_4_gram6 : Tree 12 := .split 2 0x97848742 1 2 (49119761122778) box29715_4_gram7 box29715_4_gram10
private theorem box29715_4_gram6_checked : box29715_4_gram6.checkToFrom row29715Orientation.signs (fun _ => false) box29715_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box29715_4_gram6_run box29715_4_gram6_left_eq box29715_4_gram6_right_eq box29715_4_gram7_checked box29715_4_gram10_checked

def box29715_4_gram2 : Tree 12 := .split 1 0x4251 2 4 (-143642922516956) box29715_4_gram3 box29715_4_gram6
private theorem box29715_4_gram2_checked : box29715_4_gram2.checkToFrom row29715Orientation.signs (fun _ => false) box29715_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box29715_4_gram2_run box29715_4_gram2_left_eq box29715_4_gram2_right_eq box29715_4_gram3_checked box29715_4_gram6_checked

private def box29715_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram1_right.bind (run row29715Orientation.signs 10 0x4382837243727352874242515241432121303210))).map Grid.toRows)
private def box29715_4_gram11_run0 : Option (Grid 12) := box29715_4_gram11_run0Rows.map Grid.ofRows
private theorem box29715_4_gram11_run0_eq : (box29715_4_gram1_right.bind (run row29715Orientation.signs 10 0x4382837243727352874242515241432121303210)) = box29715_4_gram11_run0 := by decide +kernel

private theorem box29715_4_gram11_run : box29715_4_gram1_right.bind (run row29715Orientation.signs 10 0x4382837243727352874242515241432121303210) = box29715_4_gram11_run0 :=
  box29715_4_gram11_run0_eq

def box29715_4_gram11 : Tree 12 := .close 10 0x4382837243727352874242515241432121303210
private theorem box29715_4_gram11_checked : box29715_4_gram11.checkToFrom row29715Orientation.signs (fun _ => false) box29715_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box29715_4_gram11_run (by decide +kernel)

def box29715_4_gram1 : Tree 12 := .split 0 0x0 1 2 (79255968007871) box29715_4_gram2 box29715_4_gram11
private theorem box29715_4_gram1_checked : box29715_4_gram1.checkToFrom row29715Orientation.signs (fun _ => false) box29715_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box29715_4_gram1_run box29715_4_gram1_left_eq box29715_4_gram1_right_eq box29715_4_gram2_checked box29715_4_gram11_checked

private def box29715_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram0_right.bind (run row29715Orientation.signs 2 0x52b68742))).map Grid.toRows)
private def box29715_4_gram12_run0 : Option (Grid 12) := box29715_4_gram12_run0Rows.map Grid.ofRows
private theorem box29715_4_gram12_run0_eq : (box29715_4_gram0_right.bind (run row29715Orientation.signs 2 0x52b68742)) = box29715_4_gram12_run0 := by decide +kernel

private theorem box29715_4_gram12_run : box29715_4_gram0_right.bind (run row29715Orientation.signs 2 0x52b68742) = box29715_4_gram12_run0 :=
  box29715_4_gram12_run0_eq

private def box29715_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_4_gram12_run0 0 0 1 2 (85077630362261) false).map Grid.toRows)
private def box29715_4_gram12_left : Option (Grid 12) := box29715_4_gram12_leftRows.map Grid.ofRows
private theorem box29715_4_gram12_left_eq : splitChild? row29715Orientation.signs box29715_4_gram12_run0 0 0 1 2 (85077630362261) false = box29715_4_gram12_left := by decide +kernel

private def box29715_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_4_gram12_run0 0 0 1 2 (85077630362261) true).map Grid.toRows)
private def box29715_4_gram12_right : Option (Grid 12) := box29715_4_gram12_rightRows.map Grid.ofRows
private theorem box29715_4_gram12_right_eq : splitChild? row29715Orientation.signs box29715_4_gram12_run0 0 0 1 2 (85077630362261) true = box29715_4_gram12_right := by decide +kernel

private def box29715_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram12_left.bind (run row29715Orientation.signs 1 0x9281))).map Grid.toRows)
private def box29715_4_gram13_run0 : Option (Grid 12) := box29715_4_gram13_run0Rows.map Grid.ofRows
private theorem box29715_4_gram13_run0_eq : (box29715_4_gram12_left.bind (run row29715Orientation.signs 1 0x9281)) = box29715_4_gram13_run0 := by decide +kernel

private theorem box29715_4_gram13_run : box29715_4_gram12_left.bind (run row29715Orientation.signs 1 0x9281) = box29715_4_gram13_run0 :=
  box29715_4_gram13_run0_eq

private def box29715_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_4_gram13_run0 0 0 2 4 (-67399374967193) false).map Grid.toRows)
private def box29715_4_gram13_left : Option (Grid 12) := box29715_4_gram13_leftRows.map Grid.ofRows
private theorem box29715_4_gram13_left_eq : splitChild? row29715Orientation.signs box29715_4_gram13_run0 0 0 2 4 (-67399374967193) false = box29715_4_gram13_left := by decide +kernel

private def box29715_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_4_gram13_run0 0 0 2 4 (-67399374967193) true).map Grid.toRows)
private def box29715_4_gram13_right : Option (Grid 12) := box29715_4_gram13_rightRows.map Grid.ofRows
private theorem box29715_4_gram13_right_eq : splitChild? row29715Orientation.signs box29715_4_gram13_run0 0 0 2 4 (-67399374967193) true = box29715_4_gram13_right := by decide +kernel

private theorem box29715_4_gram14_run : box29715_4_gram13_left.bind (run row29715Orientation.signs 0 0x0) = box29715_4_gram13_left :=
  run_from_zero row29715Orientation.signs 0 box29715_4_gram13_left

private def box29715_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_4_gram13_left 0 0 1 2 (52030592299973) false).map Grid.toRows)
private def box29715_4_gram14_left : Option (Grid 12) := box29715_4_gram14_leftRows.map Grid.ofRows
private theorem box29715_4_gram14_left_eq : splitChild? row29715Orientation.signs box29715_4_gram13_left 0 0 1 2 (52030592299973) false = box29715_4_gram14_left := by decide +kernel

private def box29715_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_4_gram13_left 0 0 1 2 (52030592299973) true).map Grid.toRows)
private def box29715_4_gram14_right : Option (Grid 12) := box29715_4_gram14_rightRows.map Grid.ofRows
private theorem box29715_4_gram14_right_eq : splitChild? row29715Orientation.signs box29715_4_gram13_left 0 0 1 2 (52030592299973) true = box29715_4_gram14_right := by decide +kernel

private def box29715_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram14_left.bind (run row29715Orientation.signs 6 0x514252b6b265b29192815241))).map Grid.toRows)
private def box29715_4_gram15_run0 : Option (Grid 12) := box29715_4_gram15_run0Rows.map Grid.ofRows
private theorem box29715_4_gram15_run0_eq : (box29715_4_gram14_left.bind (run row29715Orientation.signs 6 0x514252b6b265b29192815241)) = box29715_4_gram15_run0 := by decide +kernel

private theorem box29715_4_gram15_run : box29715_4_gram14_left.bind (run row29715Orientation.signs 6 0x514252b6b265b29192815241) = box29715_4_gram15_run0 :=
  box29715_4_gram15_run0_eq

def box29715_4_gram15 : Tree 12 := .close 6 0x514252b6b265b29192815241
private theorem box29715_4_gram15_checked : box29715_4_gram15.checkToFrom row29715Orientation.signs (fun _ => false) box29715_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box29715_4_gram15_run (by decide +kernel)

private def box29715_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram14_right.bind (run row29715Orientation.signs 30 0x92839243839283724372943292b173a5b265928342737543524383724372532152b673a5b2655321432152b6b2655273738243828372524183213210))).map Grid.toRows)
private def box29715_4_gram16_run0 : Option (Grid 12) := box29715_4_gram16_run0Rows.map Grid.ofRows
private theorem box29715_4_gram16_run0_eq : (box29715_4_gram14_right.bind (run row29715Orientation.signs 30 0x92839243839283724372943292b173a5b265928342737543524383724372532152b673a5b2655321432152b6b2655273738243828372524183213210)) = box29715_4_gram16_run0 := by decide +kernel

private theorem box29715_4_gram16_run : box29715_4_gram14_right.bind (run row29715Orientation.signs 30 0x92839243839283724372943292b173a5b265928342737543524383724372532152b673a5b2655321432152b6b2655273738243828372524183213210) = box29715_4_gram16_run0 :=
  box29715_4_gram16_run0_eq

def box29715_4_gram16 : Tree 12 := .close 30 0x92839243839283724372943292b173a5b265928342737543524383724372532152b673a5b2655321432152b6b2655273738243828372524183213210
private theorem box29715_4_gram16_checked : box29715_4_gram16.checkToFrom row29715Orientation.signs (fun _ => false) box29715_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box29715_4_gram16_run (by decide +kernel)

def box29715_4_gram14 : Tree 12 := .split 0 0x0 1 2 (52030592299973) box29715_4_gram15 box29715_4_gram16
private theorem box29715_4_gram14_checked : box29715_4_gram14.checkToFrom row29715Orientation.signs (fun _ => false) box29715_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box29715_4_gram14_run box29715_4_gram14_left_eq box29715_4_gram14_right_eq box29715_4_gram15_checked box29715_4_gram16_checked

private def box29715_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram13_right.bind (run row29715Orientation.signs 9 0x924194219486926486727642428776848742))).map Grid.toRows)
private def box29715_4_gram17_run0 : Option (Grid 12) := box29715_4_gram17_run0Rows.map Grid.ofRows
private theorem box29715_4_gram17_run0_eq : (box29715_4_gram13_right.bind (run row29715Orientation.signs 9 0x924194219486926486727642428776848742)) = box29715_4_gram17_run0 := by decide +kernel

private theorem box29715_4_gram17_run : box29715_4_gram13_right.bind (run row29715Orientation.signs 9 0x924194219486926486727642428776848742) = box29715_4_gram17_run0 :=
  box29715_4_gram17_run0_eq

def box29715_4_gram17 : Tree 12 := .close 9 0x924194219486926486727642428776848742
private theorem box29715_4_gram17_checked : box29715_4_gram17.checkToFrom row29715Orientation.signs (fun _ => false) box29715_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box29715_4_gram17_run (by decide +kernel)

def box29715_4_gram13 : Tree 12 := .split 1 0x9281 2 4 (-67399374967193) box29715_4_gram14 box29715_4_gram17
private theorem box29715_4_gram13_checked : box29715_4_gram13.checkToFrom row29715Orientation.signs (fun _ => false) box29715_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box29715_4_gram13_run box29715_4_gram13_left_eq box29715_4_gram13_right_eq box29715_4_gram14_checked box29715_4_gram17_checked

private def box29715_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_4_gram12_right.bind (run row29715Orientation.signs 18 0x705475a350737382708280328321532150212130321052b6b26552737382832121303210))).map Grid.toRows)
private def box29715_4_gram18_run0 : Option (Grid 12) := box29715_4_gram18_run0Rows.map Grid.ofRows
private theorem box29715_4_gram18_run0_eq : (box29715_4_gram12_right.bind (run row29715Orientation.signs 18 0x705475a350737382708280328321532150212130321052b6b26552737382832121303210)) = box29715_4_gram18_run0 := by decide +kernel

private theorem box29715_4_gram18_run : box29715_4_gram12_right.bind (run row29715Orientation.signs 18 0x705475a350737382708280328321532150212130321052b6b26552737382832121303210) = box29715_4_gram18_run0 :=
  box29715_4_gram18_run0_eq

def box29715_4_gram18 : Tree 12 := .close 18 0x705475a350737382708280328321532150212130321052b6b26552737382832121303210
private theorem box29715_4_gram18_checked : box29715_4_gram18.checkToFrom row29715Orientation.signs (fun _ => false) box29715_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box29715_4_gram18_run (by decide +kernel)

def box29715_4_gram12 : Tree 12 := .split 2 0x52b68742 1 2 (85077630362261) box29715_4_gram13 box29715_4_gram18
private theorem box29715_4_gram12_checked : box29715_4_gram12.checkToFrom row29715Orientation.signs (fun _ => false) box29715_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box29715_4_gram12_run box29715_4_gram12_left_eq box29715_4_gram12_right_eq box29715_4_gram13_checked box29715_4_gram18_checked

def box29715_4_gram0 : Tree 12 := .split 6 0x21303210948673a5a4702130 2 4 (-109576446676026) box29715_4_gram1 box29715_4_gram12
private theorem box29715_4_gram0_checked : box29715_4_gram0.checkToFrom row29715Orientation.signs (fun _ => false) box29715_4_start = true :=
  Tree.checkToFrom_split_eq box29715_4_gram0_run box29715_4_gram0_left_eq box29715_4_gram0_right_eq box29715_4_gram1_checked box29715_4_gram12_checked

def box29715_4 : CoherenceTree 12 := .box box29715_4_gram0

theorem box29715_4_checked : box29715_4.withAngles row29715Pattern row29715Orientation.signs row29715Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29715Pattern) (s := row29715Orientation.signs) (cuts := row29715Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box29715_4_gram0)
    box29715_4_start_eq box29715_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
