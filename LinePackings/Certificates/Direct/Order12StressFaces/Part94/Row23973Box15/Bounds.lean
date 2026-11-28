module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23973 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23973_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23973Pattern row23973Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box23973_15_start : Option (Grid 12) := box23973_15_startRows.map Grid.ofRows
theorem box23973_15_start_eq : (some (angleStart row23973Pattern row23973Cuts (209329421742506, 209698857649439))) = box23973_15_start := by decide +kernel

def box23973_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_start.bind (run row23973Orientation.signs 21 0x32404253405143215021324021304253432132402130321042534321213032104251b041214021303210))).map Grid.toRows)
def box23973_15_gram0_run0 : Option (Grid 12) := box23973_15_gram0_run0Rows.map Grid.ofRows
theorem box23973_15_gram0_run0_eq : (box23973_15_start.bind (run row23973Orientation.signs 21 0x32404253405143215021324021304253432132402130321042534321213032104251b041214021303210)) = box23973_15_gram0_run0 := by decide +kernel

theorem box23973_15_gram0_run : box23973_15_start.bind (run row23973Orientation.signs 21 0x32404253405143215021324021304253432132402130321042534321213032104251b041214021303210) = box23973_15_gram0_run0 :=
  box23973_15_gram0_run0_eq

def box23973_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram0_run0 0 0 0 7 (159674737204402) false).map Grid.toRows)
def box23973_15_gram0_left : Option (Grid 12) := box23973_15_gram0_leftRows.map Grid.ofRows
theorem box23973_15_gram0_left_eq : splitChild? row23973Orientation.signs box23973_15_gram0_run0 0 0 0 7 (159674737204402) false = box23973_15_gram0_left := by decide +kernel

def box23973_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram0_run0 0 0 0 7 (159674737204402) true).map Grid.toRows)
def box23973_15_gram0_right : Option (Grid 12) := box23973_15_gram0_rightRows.map Grid.ofRows
theorem box23973_15_gram0_right_eq : splitChild? row23973Orientation.signs box23973_15_gram0_run0 0 0 0 7 (159674737204402) true = box23973_15_gram0_right := by decide +kernel

theorem box23973_15_gram12_run : box23973_15_gram0_right.bind (run row23973Orientation.signs 0 0x0) = box23973_15_gram0_right :=
  run_from_zero row23973Orientation.signs 0 box23973_15_gram0_right

def box23973_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram0_right 0 0 0 7 (184686797426920) false).map Grid.toRows)
def box23973_15_gram12_left : Option (Grid 12) := box23973_15_gram12_leftRows.map Grid.ofRows
theorem box23973_15_gram12_left_eq : splitChild? row23973Orientation.signs box23973_15_gram0_right 0 0 0 7 (184686797426920) false = box23973_15_gram12_left := by decide +kernel

def box23973_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram0_right 0 0 0 7 (184686797426920) true).map Grid.toRows)
def box23973_15_gram12_right : Option (Grid 12) := box23973_15_gram12_rightRows.map Grid.ofRows
theorem box23973_15_gram12_right_eq : splitChild? row23973Orientation.signs box23973_15_gram0_right 0 0 0 7 (184686797426920) true = box23973_15_gram12_right := by decide +kernel

theorem box23973_15_gram13_run : box23973_15_gram12_left.bind (run row23973Orientation.signs 0 0x0) = box23973_15_gram12_left :=
  run_from_zero row23973Orientation.signs 0 box23973_15_gram12_left

def box23973_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram12_left 0 0 1 2 (84673913838104) false).map Grid.toRows)
def box23973_15_gram13_left : Option (Grid 12) := box23973_15_gram13_leftRows.map Grid.ofRows
theorem box23973_15_gram13_left_eq : splitChild? row23973Orientation.signs box23973_15_gram12_left 0 0 1 2 (84673913838104) false = box23973_15_gram13_left := by decide +kernel

def box23973_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram12_left 0 0 1 2 (84673913838104) true).map Grid.toRows)
def box23973_15_gram13_right : Option (Grid 12) := box23973_15_gram13_rightRows.map Grid.ofRows
theorem box23973_15_gram13_right_eq : splitChild? row23973Orientation.signs box23973_15_gram12_left 0 0 1 2 (84673913838104) true = box23973_15_gram13_right := by decide +kernel

def box23973_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_gram13_left.bind (run row23973Orientation.signs 24 0xa2414253a143a34032402140a072635265424051a24153214253a243a1434321502132402140a3544051532143215021))).map Grid.toRows)
def box23973_15_gram14_run0 : Option (Grid 12) := box23973_15_gram14_run0Rows.map Grid.ofRows
theorem box23973_15_gram14_run0_eq : (box23973_15_gram13_left.bind (run row23973Orientation.signs 24 0xa2414253a143a34032402140a072635265424051a24153214253a243a1434321502132402140a3544051532143215021)) = box23973_15_gram14_run0 := by decide +kernel

theorem box23973_15_gram14_run : box23973_15_gram13_left.bind (run row23973Orientation.signs 24 0xa2414253a143a34032402140a072635265424051a24153214253a243a1434321502132402140a3544051532143215021) = box23973_15_gram14_run0 :=
  box23973_15_gram14_run0_eq

def box23973_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram14_run0 0 0 0 7 (172180767315661) false).map Grid.toRows)
def box23973_15_gram14_left : Option (Grid 12) := box23973_15_gram14_leftRows.map Grid.ofRows
theorem box23973_15_gram14_left_eq : splitChild? row23973Orientation.signs box23973_15_gram14_run0 0 0 0 7 (172180767315661) false = box23973_15_gram14_left := by decide +kernel

def box23973_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram14_run0 0 0 0 7 (172180767315661) true).map Grid.toRows)
def box23973_15_gram14_right : Option (Grid 12) := box23973_15_gram14_rightRows.map Grid.ofRows
theorem box23973_15_gram14_right_eq : splitChild? row23973Orientation.signs box23973_15_gram14_run0 0 0 0 7 (172180767315661) true = box23973_15_gram14_right := by decide +kernel

def box23973_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_gram13_right.bind (run row23973Orientation.signs 14 0x42537432324040514321502121304253324042534051432150212130))).map Grid.toRows)
def box23973_15_gram29_run0 : Option (Grid 12) := box23973_15_gram29_run0Rows.map Grid.ofRows
theorem box23973_15_gram29_run0_eq : (box23973_15_gram13_right.bind (run row23973Orientation.signs 14 0x42537432324040514321502121304253324042534051432150212130)) = box23973_15_gram29_run0 := by decide +kernel

theorem box23973_15_gram29_run : box23973_15_gram13_right.bind (run row23973Orientation.signs 14 0x42537432324040514321502121304253324042534051432150212130) = box23973_15_gram29_run0 :=
  box23973_15_gram29_run0_eq

def box23973_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram29_run0 0 0 0 7 (172180767315661) false).map Grid.toRows)
def box23973_15_gram29_left : Option (Grid 12) := box23973_15_gram29_leftRows.map Grid.ofRows
theorem box23973_15_gram29_left_eq : splitChild? row23973Orientation.signs box23973_15_gram29_run0 0 0 0 7 (172180767315661) false = box23973_15_gram29_left := by decide +kernel

def box23973_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram29_run0 0 0 0 7 (172180767315661) true).map Grid.toRows)
def box23973_15_gram29_right : Option (Grid 12) := box23973_15_gram29_rightRows.map Grid.ofRows
theorem box23973_15_gram29_right_eq : splitChild? row23973Orientation.signs box23973_15_gram29_run0 0 0 0 7 (172180767315661) true = box23973_15_gram29_right := by decide +kernel

def box23973_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_gram29_right.bind (run row23973Orientation.signs 8 0xa243a1757532a143a372732121307120))).map Grid.toRows)
def box23973_15_gram39_run0 : Option (Grid 12) := box23973_15_gram39_run0Rows.map Grid.ofRows
theorem box23973_15_gram39_run0_eq : (box23973_15_gram29_right.bind (run row23973Orientation.signs 8 0xa243a1757532a143a372732121307120)) = box23973_15_gram39_run0 := by decide +kernel

theorem box23973_15_gram39_run : box23973_15_gram29_right.bind (run row23973Orientation.signs 8 0xa243a1757532a143a372732121307120) = box23973_15_gram39_run0 :=
  box23973_15_gram39_run0_eq

def box23973_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram39_run0 0 0 1 2 (96593635421364) false).map Grid.toRows)
def box23973_15_gram39_left : Option (Grid 12) := box23973_15_gram39_leftRows.map Grid.ofRows
theorem box23973_15_gram39_left_eq : splitChild? row23973Orientation.signs box23973_15_gram39_run0 0 0 1 2 (96593635421364) false = box23973_15_gram39_left := by decide +kernel

def box23973_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram39_run0 0 0 1 2 (96593635421364) true).map Grid.toRows)
def box23973_15_gram39_right : Option (Grid 12) := box23973_15_gram39_rightRows.map Grid.ofRows
theorem box23973_15_gram39_right_eq : splitChild? row23973Orientation.signs box23973_15_gram39_run0 0 0 1 2 (96593635421364) true = box23973_15_gram39_right := by decide +kernel

theorem box23973_15_gram48_run : box23973_15_gram12_right.bind (run row23973Orientation.signs 0 0x0) = box23973_15_gram12_right :=
  run_from_zero row23973Orientation.signs 0 box23973_15_gram12_right

def box23973_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram12_right 0 0 1 2 (84673913838104) false).map Grid.toRows)
def box23973_15_gram48_left : Option (Grid 12) := box23973_15_gram48_leftRows.map Grid.ofRows
theorem box23973_15_gram48_left_eq : splitChild? row23973Orientation.signs box23973_15_gram12_right 0 0 1 2 (84673913838104) false = box23973_15_gram48_left := by decide +kernel

def box23973_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram12_right 0 0 1 2 (84673913838104) true).map Grid.toRows)
def box23973_15_gram48_right : Option (Grid 12) := box23973_15_gram48_rightRows.map Grid.ofRows
theorem box23973_15_gram48_right_eq : splitChild? row23973Orientation.signs box23973_15_gram12_right 0 0 1 2 (84673913838104) true = box23973_15_gram48_right := by decide +kernel

def box23973_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_gram48_left.bind (run row23973Orientation.signs 18 0xb3544253b54253214321b240324021404253405153214321502132402140405143215021))).map Grid.toRows)
def box23973_15_gram49_run0 : Option (Grid 12) := box23973_15_gram49_run0Rows.map Grid.ofRows
theorem box23973_15_gram49_run0_eq : (box23973_15_gram48_left.bind (run row23973Orientation.signs 18 0xb3544253b54253214321b240324021404253405153214321502132402140405143215021)) = box23973_15_gram49_run0 := by decide +kernel

theorem box23973_15_gram49_run : box23973_15_gram48_left.bind (run row23973Orientation.signs 18 0xb3544253b54253214321b240324021404253405153214321502132402140405143215021) = box23973_15_gram49_run0 :=
  box23973_15_gram49_run0_eq

def box23973_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram49_run0 0 0 0 7 (197192827538179) false).map Grid.toRows)
def box23973_15_gram49_left : Option (Grid 12) := box23973_15_gram49_leftRows.map Grid.ofRows
theorem box23973_15_gram49_left_eq : splitChild? row23973Orientation.signs box23973_15_gram49_run0 0 0 0 7 (197192827538179) false = box23973_15_gram49_left := by decide +kernel

def box23973_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram49_run0 0 0 0 7 (197192827538179) true).map Grid.toRows)
def box23973_15_gram49_right : Option (Grid 12) := box23973_15_gram49_rightRows.map Grid.ofRows
theorem box23973_15_gram49_right_eq : splitChild? row23973Orientation.signs box23973_15_gram49_run0 0 0 0 7 (197192827538179) true = box23973_15_gram49_right := by decide +kernel

def box23973_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_gram49_right.bind (run row23973Orientation.signs 32 0xb15461936342b0426042b26164b0b5846193b283b3426342b0426042853281328271b26164b085b46193b283b3426342b0426042843281328271b26164b06193b283b3426342b04260428132b26164b06193b283b34263426142b0426042827164b06193b283b342634260428132827164b0b042604295328132827164b0b28392439143b342b04281328271b283b34281328271813282718132b28182717120))).map Grid.toRows)
def box23973_15_gram59_run0 : Option (Grid 12) := box23973_15_gram59_run0Rows.map Grid.ofRows
theorem box23973_15_gram59_run0_eq : (box23973_15_gram49_right.bind (run row23973Orientation.signs 32 0xb15461936342b0426042b26164b0b5846193b283b3426342b0426042853281328271b26164b085b46193b283b3426342b0426042843281328271b26164b06193b283b3426342b04260428132b26164b06193b283b34263426142b0426042827164b06193b283b342634260428132827164b0b042604295328132827164b0b28392439143b342b04281328271b283b34281328271813282718132b28182717120)) = box23973_15_gram59_run0 := by decide +kernel

def box23973_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_gram59_run0.bind (run row23973Orientation.signs 32 0xb15461936342b0426042b26164b0b5846193b283b3426342b0426042853281328271b26164b085b46193b283b3426342b0426042843281328271b26164b06193b283b3426342b04260428132b26164b06193b283b34263426142b04260428271))).map Grid.toRows)
def box23973_15_gram59_run32 : Option (Grid 12) := box23973_15_gram59_run32Rows.map Grid.ofRows
theorem box23973_15_gram59_run32_eq : (box23973_15_gram59_run0.bind (run row23973Orientation.signs 32 0xb15461936342b0426042b26164b0b5846193b283b3426342b0426042853281328271b26164b085b46193b283b3426342b0426042843281328271b26164b06193b283b3426342b04260428132b26164b06193b283b34263426142b04260428271)) = box23973_15_gram59_run32 := by decide +kernel

def box23973_15_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_gram59_run32.bind (run row23973Orientation.signs 16 0xb15461936342b0426042b26164b0b5846193b283b3426342b042604285328132))).map Grid.toRows)
def box23973_15_gram59_run64 : Option (Grid 12) := box23973_15_gram59_run64Rows.map Grid.ofRows
theorem box23973_15_gram59_run64_eq : (box23973_15_gram59_run32.bind (run row23973Orientation.signs 16 0xb15461936342b0426042b26164b0b5846193b283b3426342b042604285328132)) = box23973_15_gram59_run64 := by decide +kernel

theorem box23973_15_gram59_run : box23973_15_gram49_right.bind (run row23973Orientation.signs 80 0xb15461936342b0426042b26164b0b5846193b283b3426342b0426042853281328271b26164b085b46193b283b3426342b0426042843281328271b26164b06193b283b3426342b04260428132b26164b06193b283b34263426142b0426042827164b06193b283b342634260428132827164b0b042604295328132827164b0b28392439143b342b04281328271b283b34281328271813282718132b28182717120) = box23973_15_gram59_run64 :=
  run_from_eq row23973Orientation.signs 32 48 0xb15461936342b0426042b26164b0b5846193b283b3426342b0426042853281328271b26164b085b46193b283b3426342b0426042843281328271b26164b06193b283b3426342b04260428132b26164b06193b283b34263426142b0426042827164b06193b283b342634260428132827164b0b042604295328132827164b0b28392439143b342b04281328271b283b34281328271813282718132b28182717120 box23973_15_gram59_run0_eq (run_from_eq row23973Orientation.signs 32 16 0xb15461936342b0426042b26164b0b5846193b283b3426342b0426042853281328271b26164b085b46193b283b3426342b0426042843281328271b26164b06193b283b3426342b04260428132b26164b06193b283b34263426142b04260428271 box23973_15_gram59_run32_eq (box23973_15_gram59_run64_eq))

def box23973_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram59_run64 0 0 1 2 (75213843079699) false).map Grid.toRows)
def box23973_15_gram59_left : Option (Grid 12) := box23973_15_gram59_leftRows.map Grid.ofRows
theorem box23973_15_gram59_left_eq : splitChild? row23973Orientation.signs box23973_15_gram59_run64 0 0 1 2 (75213843079699) false = box23973_15_gram59_left := by decide +kernel

def box23973_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram59_run64 0 0 1 2 (75213843079699) true).map Grid.toRows)
def box23973_15_gram59_right : Option (Grid 12) := box23973_15_gram59_rightRows.map Grid.ofRows
theorem box23973_15_gram59_right_eq : splitChild? row23973Orientation.signs box23973_15_gram59_run64 0 0 1 2 (75213843079699) true = box23973_15_gram59_right := by decide +kernel

theorem box23973_15_gram66_run : box23973_15_gram48_right.bind (run row23973Orientation.signs 0 0x0) = box23973_15_gram48_right :=
  run_from_zero row23973Orientation.signs 0 box23973_15_gram48_right

def box23973_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram48_right 0 0 0 7 (197192827538179) false).map Grid.toRows)
def box23973_15_gram66_left : Option (Grid 12) := box23973_15_gram66_leftRows.map Grid.ofRows
theorem box23973_15_gram66_left_eq : splitChild? row23973Orientation.signs box23973_15_gram48_right 0 0 0 7 (197192827538179) false = box23973_15_gram66_left := by decide +kernel

def box23973_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram48_right 0 0 0 7 (197192827538179) true).map Grid.toRows)
def box23973_15_gram66_right : Option (Grid 12) := box23973_15_gram66_rightRows.map Grid.ofRows
theorem box23973_15_gram66_right_eq : splitChild? row23973Orientation.signs box23973_15_gram48_right 0 0 0 7 (197192827538179) true = box23973_15_gram66_right := by decide +kernel

def box23973_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_gram66_left.bind (run row23973Orientation.signs 1 0x7320))).map Grid.toRows)
def box23973_15_gram67_run0 : Option (Grid 12) := box23973_15_gram67_run0Rows.map Grid.ofRows
theorem box23973_15_gram67_run0_eq : (box23973_15_gram66_left.bind (run row23973Orientation.signs 1 0x7320)) = box23973_15_gram67_run0 := by decide +kernel

theorem box23973_15_gram67_run : box23973_15_gram66_left.bind (run row23973Orientation.signs 1 0x7320) = box23973_15_gram67_run0 :=
  box23973_15_gram67_run0_eq

def box23973_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram67_run0 0 0 1 2 (96593635421364) false).map Grid.toRows)
def box23973_15_gram67_left : Option (Grid 12) := box23973_15_gram67_leftRows.map Grid.ofRows
theorem box23973_15_gram67_left_eq : splitChild? row23973Orientation.signs box23973_15_gram67_run0 0 0 1 2 (96593635421364) false = box23973_15_gram67_left := by decide +kernel

def box23973_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram67_run0 0 0 1 2 (96593635421364) true).map Grid.toRows)
def box23973_15_gram67_right : Option (Grid 12) := box23973_15_gram67_rightRows.map Grid.ofRows
theorem box23973_15_gram67_right_eq : splitChild? row23973Orientation.signs box23973_15_gram67_run0 0 0 1 2 (96593635421364) true = box23973_15_gram67_right := by decide +kernel

theorem box23973_15_gram80_run : box23973_15_gram66_right.bind (run row23973Orientation.signs 0 0x0) = box23973_15_gram66_right :=
  run_from_zero row23973Orientation.signs 0 box23973_15_gram66_right

def box23973_15_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram66_right 0 0 1 2 (96593635421364) false).map Grid.toRows)
def box23973_15_gram80_left : Option (Grid 12) := box23973_15_gram80_leftRows.map Grid.ofRows
theorem box23973_15_gram80_left_eq : splitChild? row23973Orientation.signs box23973_15_gram66_right 0 0 1 2 (96593635421364) false = box23973_15_gram80_left := by decide +kernel

def box23973_15_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram66_right 0 0 1 2 (96593635421364) true).map Grid.toRows)
def box23973_15_gram80_right : Option (Grid 12) := box23973_15_gram80_rightRows.map Grid.ofRows
theorem box23973_15_gram80_right_eq : splitChild? row23973Orientation.signs box23973_15_gram66_right 0 0 1 2 (96593635421364) true = box23973_15_gram80_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
