module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box02.Bounds

/-! # Gram checks for row 11663 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_2_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram32_right.bind (run row11663Orientation.signs 3 0xa3b763b7b263))).map Grid.toRows)
private def box11663_2_gram94_run0 : Option (Grid 12) := box11663_2_gram94_run0Rows.map Grid.ofRows
private theorem box11663_2_gram94_run0_eq : (box11663_2_gram32_right.bind (run row11663Orientation.signs 3 0xa3b763b7b263)) = box11663_2_gram94_run0 := by decide +kernel

private theorem box11663_2_gram94_run : box11663_2_gram32_right.bind (run row11663Orientation.signs 3 0xa3b763b7b263) = box11663_2_gram94_run0 :=
  box11663_2_gram94_run0_eq

private def box11663_2_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram94_run0 0 0 0 11 (127553589530170) false).map Grid.toRows)
private def box11663_2_gram94_left : Option (Grid 12) := box11663_2_gram94_leftRows.map Grid.ofRows
private theorem box11663_2_gram94_left_eq : splitChild? row11663Orientation.signs box11663_2_gram94_run0 0 0 0 11 (127553589530170) false = box11663_2_gram94_left := by decide +kernel

private def box11663_2_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram94_run0 0 0 0 11 (127553589530170) true).map Grid.toRows)
private def box11663_2_gram94_right : Option (Grid 12) := box11663_2_gram94_rightRows.map Grid.ofRows
private theorem box11663_2_gram94_right_eq : splitChild? row11663Orientation.signs box11663_2_gram94_run0 0 0 0 11 (127553589530170) true = box11663_2_gram94_right := by decide +kernel

private def box11663_2_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram94_left.bind (run row11663Orientation.signs 3 0x96b870b3b830))).map Grid.toRows)
private def box11663_2_gram95_run0 : Option (Grid 12) := box11663_2_gram95_run0Rows.map Grid.ofRows
private theorem box11663_2_gram95_run0_eq : (box11663_2_gram94_left.bind (run row11663Orientation.signs 3 0x96b870b3b830)) = box11663_2_gram95_run0 := by decide +kernel

private theorem box11663_2_gram95_run : box11663_2_gram94_left.bind (run row11663Orientation.signs 3 0x96b870b3b830) = box11663_2_gram95_run0 :=
  box11663_2_gram95_run0_eq

private def box11663_2_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram95_run0 0 0 8 11 (-64780546543971) false).map Grid.toRows)
private def box11663_2_gram95_left : Option (Grid 12) := box11663_2_gram95_leftRows.map Grid.ofRows
private theorem box11663_2_gram95_left_eq : splitChild? row11663Orientation.signs box11663_2_gram95_run0 0 0 8 11 (-64780546543971) false = box11663_2_gram95_left := by decide +kernel

private def box11663_2_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram95_run0 0 0 8 11 (-64780546543971) true).map Grid.toRows)
private def box11663_2_gram95_right : Option (Grid 12) := box11663_2_gram95_rightRows.map Grid.ofRows
private theorem box11663_2_gram95_right_eq : splitChild? row11663Orientation.signs box11663_2_gram95_run0 0 0 8 11 (-64780546543971) true = box11663_2_gram95_right := by decide +kernel

private def box11663_2_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram95_left.bind (run row11663Orientation.signs 11 0x91baa183ba73b38081b3b130a3b882b690b6b083b380))).map Grid.toRows)
private def box11663_2_gram96_run0 : Option (Grid 12) := box11663_2_gram96_run0Rows.map Grid.ofRows
private theorem box11663_2_gram96_run0_eq : (box11663_2_gram95_left.bind (run row11663Orientation.signs 11 0x91baa183ba73b38081b3b130a3b882b690b6b083b380)) = box11663_2_gram96_run0 := by decide +kernel

private theorem box11663_2_gram96_run : box11663_2_gram95_left.bind (run row11663Orientation.signs 11 0x91baa183ba73b38081b3b130a3b882b690b6b083b380) = box11663_2_gram96_run0 :=
  box11663_2_gram96_run0_eq

private def box11663_2_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram96_run0 0 0 3 11 (133786281348773) false).map Grid.toRows)
private def box11663_2_gram96_left : Option (Grid 12) := box11663_2_gram96_leftRows.map Grid.ofRows
private theorem box11663_2_gram96_left_eq : splitChild? row11663Orientation.signs box11663_2_gram96_run0 0 0 3 11 (133786281348773) false = box11663_2_gram96_left := by decide +kernel

private def box11663_2_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram96_run0 0 0 3 11 (133786281348773) true).map Grid.toRows)
private def box11663_2_gram96_right : Option (Grid 12) := box11663_2_gram96_rightRows.map Grid.ofRows
private theorem box11663_2_gram96_right_eq : splitChild? row11663Orientation.signs box11663_2_gram96_run0 0 0 3 11 (133786281348773) true = box11663_2_gram96_right := by decide +kernel

private def box11663_2_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram96_left.bind (run row11663Orientation.signs 32 0xb28672b3216382b032b0b28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b286519482b091b891b6b28682b0617096b893b87183b2633260b83087307083807372636032603132b06170619887b376b381b370b3b130))).map Grid.toRows)
private def box11663_2_gram97_run0 : Option (Grid 12) := box11663_2_gram97_run0Rows.map Grid.ofRows
private theorem box11663_2_gram97_run0_eq : (box11663_2_gram96_left.bind (run row11663Orientation.signs 32 0xb28672b3216382b032b0b28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b286519482b091b891b6b28682b0617096b893b87183b2633260b83087307083807372636032603132b06170619887b376b381b370b3b130)) = box11663_2_gram97_run0 := by decide +kernel

private def box11663_2_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram97_run0.bind (run row11663Orientation.signs 13 0xb28672b3216382b032b0b28682b0b28682b0b28682b0b28682b0))).map Grid.toRows)
private def box11663_2_gram97_run32 : Option (Grid 12) := box11663_2_gram97_run32Rows.map Grid.ofRows
private theorem box11663_2_gram97_run32_eq : (box11663_2_gram97_run0.bind (run row11663Orientation.signs 13 0xb28672b3216382b032b0b28682b0b28682b0b28682b0b28682b0)) = box11663_2_gram97_run32 := by decide +kernel

private theorem box11663_2_gram97_run : box11663_2_gram96_left.bind (run row11663Orientation.signs 45 0xb28672b3216382b032b0b28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b286519482b091b891b6b28682b0617096b893b87183b2633260b83087307083807372636032603132b06170619887b376b381b370b3b130) = box11663_2_gram97_run32 :=
  run_from_eq row11663Orientation.signs 32 13 0xb28672b3216382b032b0b28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b286519482b091b891b6b28682b0617096b893b87183b2633260b83087307083807372636032603132b06170619887b376b381b370b3b130 box11663_2_gram97_run0_eq (box11663_2_gram97_run32_eq)

private def box11663_2_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram97_run32 0 0 8 11 (-86089779407868) false).map Grid.toRows)
private def box11663_2_gram97_left : Option (Grid 12) := box11663_2_gram97_leftRows.map Grid.ofRows
private theorem box11663_2_gram97_left_eq : splitChild? row11663Orientation.signs box11663_2_gram97_run32 0 0 8 11 (-86089779407868) false = box11663_2_gram97_left := by decide +kernel

private def box11663_2_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram97_run32 0 0 8 11 (-86089779407868) true).map Grid.toRows)
private def box11663_2_gram97_right : Option (Grid 12) := box11663_2_gram97_rightRows.map Grid.ofRows
private theorem box11663_2_gram97_right_eq : splitChild? row11663Orientation.signs box11663_2_gram97_run32 0 0 8 11 (-86089779407868) true = box11663_2_gram97_right := by decide +kernel

private def box11663_2_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram97_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_2_gram98_run0 : Option (Grid 12) := box11663_2_gram98_run0Rows.map Grid.ofRows
private theorem box11663_2_gram98_run0_eq : (box11663_2_gram97_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_2_gram98_run0 := by decide +kernel

private theorem box11663_2_gram98_run : box11663_2_gram97_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_2_gram98_run0 :=
  box11663_2_gram98_run0_eq

def box11663_2_gram98 : Tree 12 := .close 1 0xb083
private theorem box11663_2_gram98_checked : box11663_2_gram98.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram97_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram98_run (by decide +kernel)

private def box11663_2_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram97_right.bind (run row11663Orientation.signs 32 0x503150212130321053a751a771a521a5519451635392a15295326532534192317521932132b09380213053a7b2869286519472b3a293a18321639532439190317521932182b072b032b093802130a3b892b891b890b853a7b28692862163752182b032b02130))).map Grid.toRows)
private def box11663_2_gram99_run0 : Option (Grid 12) := box11663_2_gram99_run0Rows.map Grid.ofRows
private theorem box11663_2_gram99_run0_eq : (box11663_2_gram97_right.bind (run row11663Orientation.signs 32 0x503150212130321053a751a771a521a5519451635392a15295326532534192317521932132b09380213053a7b2869286519472b3a293a18321639532439190317521932182b072b032b093802130a3b892b891b890b853a7b28692862163752182b032b02130)) = box11663_2_gram99_run0 := by decide +kernel

private def box11663_2_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram99_run0.bind (run row11663Orientation.signs 19 0x503150212130321053a751a771a521a5519451635392a15295326532534192317521932132b0))).map Grid.toRows)
private def box11663_2_gram99_run32 : Option (Grid 12) := box11663_2_gram99_run32Rows.map Grid.ofRows
private theorem box11663_2_gram99_run32_eq : (box11663_2_gram99_run0.bind (run row11663Orientation.signs 19 0x503150212130321053a751a771a521a5519451635392a15295326532534192317521932132b0)) = box11663_2_gram99_run32 := by decide +kernel

private theorem box11663_2_gram99_run : box11663_2_gram97_right.bind (run row11663Orientation.signs 51 0x503150212130321053a751a771a521a5519451635392a15295326532534192317521932132b09380213053a7b2869286519472b3a293a18321639532439190317521932182b072b032b093802130a3b892b891b890b853a7b28692862163752182b032b02130) = box11663_2_gram99_run32 :=
  run_from_eq row11663Orientation.signs 32 19 0x503150212130321053a751a771a521a5519451635392a15295326532534192317521932132b09380213053a7b2869286519472b3a293a18321639532439190317521932182b072b032b093802130a3b892b891b890b853a7b28692862163752182b032b02130 box11663_2_gram99_run0_eq (box11663_2_gram99_run32_eq)

def box11663_2_gram99 : Tree 12 := .close 51 0x503150212130321053a751a771a521a5519451635392a15295326532534192317521932132b09380213053a7b2869286519472b3a293a18321639532439190317521932182b072b032b093802130a3b892b891b890b853a7b28692862163752182b032b02130
private theorem box11663_2_gram99_checked : box11663_2_gram99.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram97_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram99_run (by decide +kernel)

def box11663_2_gram97 : Tree 12 := .split 45 0xb28672b3216382b032b0b28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b286519482b091b891b6b28682b0617096b893b87183b2633260b83087307083807372636032603132b06170619887b376b381b370b3b130 8 11 (-86089779407868) box11663_2_gram98 box11663_2_gram99
private theorem box11663_2_gram97_checked : box11663_2_gram97.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram96_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram97_run box11663_2_gram97_left_eq box11663_2_gram97_right_eq box11663_2_gram98_checked box11663_2_gram99_checked

private def box11663_2_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram96_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_2_gram100_run0 : Option (Grid 12) := box11663_2_gram100_run0Rows.map Grid.ofRows
private theorem box11663_2_gram100_run0_eq : (box11663_2_gram96_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_2_gram100_run0 := by decide +kernel

private theorem box11663_2_gram100_run : box11663_2_gram96_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_2_gram100_run0 :=
  box11663_2_gram100_run0_eq

def box11663_2_gram100 : Tree 12 := .close 1 0xb083
private theorem box11663_2_gram100_checked : box11663_2_gram100.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram96_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram100_run (by decide +kernel)

def box11663_2_gram96 : Tree 12 := .split 11 0x91baa183ba73b38081b3b130a3b882b690b6b083b380 3 11 (133786281348773) box11663_2_gram97 box11663_2_gram100
private theorem box11663_2_gram96_checked : box11663_2_gram96.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram95_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram96_run box11663_2_gram96_left_eq box11663_2_gram96_right_eq box11663_2_gram97_checked box11663_2_gram100_checked

private def box11663_2_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram95_right.bind (run row11663Orientation.signs 19 0x9380b260609890b6b08390836032326096b893b860b8b896b08396b8b896a07396b8b89696b8))).map Grid.toRows)
private def box11663_2_gram101_run0 : Option (Grid 12) := box11663_2_gram101_run0Rows.map Grid.ofRows
private theorem box11663_2_gram101_run0_eq : (box11663_2_gram95_right.bind (run row11663Orientation.signs 19 0x9380b260609890b6b08390836032326096b893b860b8b896b08396b8b896a07396b8b89696b8)) = box11663_2_gram101_run0 := by decide +kernel

private theorem box11663_2_gram101_run : box11663_2_gram95_right.bind (run row11663Orientation.signs 19 0x9380b260609890b6b08390836032326096b893b860b8b896b08396b8b896a07396b8b89696b8) = box11663_2_gram101_run0 :=
  box11663_2_gram101_run0_eq

private def box11663_2_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram101_run0 0 0 3 11 (140047555323911) false).map Grid.toRows)
private def box11663_2_gram101_left : Option (Grid 12) := box11663_2_gram101_leftRows.map Grid.ofRows
private theorem box11663_2_gram101_left_eq : splitChild? row11663Orientation.signs box11663_2_gram101_run0 0 0 3 11 (140047555323911) false = box11663_2_gram101_left := by decide +kernel

private def box11663_2_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram101_run0 0 0 3 11 (140047555323911) true).map Grid.toRows)
private def box11663_2_gram101_right : Option (Grid 12) := box11663_2_gram101_rightRows.map Grid.ofRows
private theorem box11663_2_gram101_right_eq : splitChild? row11663Orientation.signs box11663_2_gram101_run0 0 0 3 11 (140047555323911) true = box11663_2_gram101_right := by decide +kernel

private def box11663_2_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram101_left.bind (run row11663Orientation.signs 32 0x90b6b28692866032403182b032b06198609890b6b28682b0b28682b0b28682b0b28682b0b28682b0b28681b382b0b286a0b3b08382b0a6b893b882b6b28682b0b896b286b08382b096b8b896b0839083ba7396b8a3b893b8b8964391b13091306130))).map Grid.toRows)
private def box11663_2_gram102_run0 : Option (Grid 12) := box11663_2_gram102_run0Rows.map Grid.ofRows
private theorem box11663_2_gram102_run0_eq : (box11663_2_gram101_left.bind (run row11663Orientation.signs 32 0x90b6b28692866032403182b032b06198609890b6b28682b0b28682b0b28682b0b28682b0b28682b0b28681b382b0b286a0b3b08382b0a6b893b882b6b28682b0b896b286b08382b096b8b896b0839083ba7396b8a3b893b8b8964391b13091306130)) = box11663_2_gram102_run0 := by decide +kernel

private def box11663_2_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram102_run0.bind (run row11663Orientation.signs 17 0x90b6b28692866032403182b032b06198609890b6b28682b0b28682b0b28682b0b286))).map Grid.toRows)
private def box11663_2_gram102_run32 : Option (Grid 12) := box11663_2_gram102_run32Rows.map Grid.ofRows
private theorem box11663_2_gram102_run32_eq : (box11663_2_gram102_run0.bind (run row11663Orientation.signs 17 0x90b6b28692866032403182b032b06198609890b6b28682b0b28682b0b28682b0b286)) = box11663_2_gram102_run32 := by decide +kernel

private theorem box11663_2_gram102_run : box11663_2_gram101_left.bind (run row11663Orientation.signs 49 0x90b6b28692866032403182b032b06198609890b6b28682b0b28682b0b28682b0b28682b0b28682b0b28681b382b0b286a0b3b08382b0a6b893b882b6b28682b0b896b286b08382b096b8b896b0839083ba7396b8a3b893b8b8964391b13091306130) = box11663_2_gram102_run32 :=
  run_from_eq row11663Orientation.signs 32 17 0x90b6b28692866032403182b032b06198609890b6b28682b0b28682b0b28682b0b28682b0b28682b0b28681b382b0b286a0b3b08382b0a6b893b882b6b28682b0b896b286b08382b096b8b896b0839083ba7396b8a3b893b8b8964391b13091306130 box11663_2_gram102_run0_eq (box11663_2_gram102_run32_eq)

private def box11663_2_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram102_run32 0 0 0 11 (100318847772593) false).map Grid.toRows)
private def box11663_2_gram102_left : Option (Grid 12) := box11663_2_gram102_leftRows.map Grid.ofRows
private theorem box11663_2_gram102_left_eq : splitChild? row11663Orientation.signs box11663_2_gram102_run32 0 0 0 11 (100318847772593) false = box11663_2_gram102_left := by decide +kernel

private def box11663_2_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram102_run32 0 0 0 11 (100318847772593) true).map Grid.toRows)
private def box11663_2_gram102_right : Option (Grid 12) := box11663_2_gram102_rightRows.map Grid.ofRows
private theorem box11663_2_gram102_right_eq : splitChild? row11663Orientation.signs box11663_2_gram102_run32 0 0 0 11 (100318847772593) true = box11663_2_gram102_right := by decide +kernel

private def box11663_2_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram102_left.bind (run row11663Orientation.signs 24 0x42a5a493a29342934361932193802130321064b921b990b8619891b6b286928681b361b380b382b021b0b480b1302130))).map Grid.toRows)
private def box11663_2_gram103_run0 : Option (Grid 12) := box11663_2_gram103_run0Rows.map Grid.ofRows
private theorem box11663_2_gram103_run0_eq : (box11663_2_gram102_left.bind (run row11663Orientation.signs 24 0x42a5a493a29342934361932193802130321064b921b990b8619891b6b286928681b361b380b382b021b0b480b1302130)) = box11663_2_gram103_run0 := by decide +kernel

private theorem box11663_2_gram103_run : box11663_2_gram102_left.bind (run row11663Orientation.signs 24 0x42a5a493a29342934361932193802130321064b921b990b8619891b6b286928681b361b380b382b021b0b480b1302130) = box11663_2_gram103_run0 :=
  box11663_2_gram103_run0_eq

def box11663_2_gram103 : Tree 12 := .close 24 0x42a5a493a29342934361932193802130321064b921b990b8619891b6b286928681b361b380b382b021b0b480b1302130
private theorem box11663_2_gram103_checked : box11663_2_gram103.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram102_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram103_run (by decide +kernel)

private def box11663_2_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram102_right.bind (run row11663Orientation.signs 32 0x42a5a29342934361932132b0a4909380213064b9a0b8619890b6b2869286ba73a392a092a06291326132603282b032b0213090b860b8b2869286a693a29382b032b0b4809380))).map Grid.toRows)
private def box11663_2_gram104_run0 : Option (Grid 12) := box11663_2_gram104_run0Rows.map Grid.ofRows
private theorem box11663_2_gram104_run0_eq : (box11663_2_gram102_right.bind (run row11663Orientation.signs 32 0x42a5a29342934361932132b0a4909380213064b9a0b8619890b6b2869286ba73a392a092a06291326132603282b032b0213090b860b8b2869286a693a29382b032b0b4809380)) = box11663_2_gram104_run0 := by decide +kernel

private def box11663_2_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram104_run0.bind (run row11663Orientation.signs 3 0x42a5a2934293))).map Grid.toRows)
private def box11663_2_gram104_run32 : Option (Grid 12) := box11663_2_gram104_run32Rows.map Grid.ofRows
private theorem box11663_2_gram104_run32_eq : (box11663_2_gram104_run0.bind (run row11663Orientation.signs 3 0x42a5a2934293)) = box11663_2_gram104_run32 := by decide +kernel

private theorem box11663_2_gram104_run : box11663_2_gram102_right.bind (run row11663Orientation.signs 35 0x42a5a29342934361932132b0a4909380213064b9a0b8619890b6b2869286ba73a392a092a06291326132603282b032b0213090b860b8b2869286a693a29382b032b0b4809380) = box11663_2_gram104_run32 :=
  run_from_eq row11663Orientation.signs 32 3 0x42a5a29342934361932132b0a4909380213064b9a0b8619890b6b2869286ba73a392a092a06291326132603282b032b0213090b860b8b2869286a693a29382b032b0b4809380 box11663_2_gram104_run0_eq (box11663_2_gram104_run32_eq)

def box11663_2_gram104 : Tree 12 := .close 35 0x42a5a29342934361932132b0a4909380213064b9a0b8619890b6b2869286ba73a392a092a06291326132603282b032b0213090b860b8b2869286a693a29382b032b0b4809380
private theorem box11663_2_gram104_checked : box11663_2_gram104.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram102_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram104_run (by decide +kernel)

def box11663_2_gram102 : Tree 12 := .split 49 0x90b6b28692866032403182b032b06198609890b6b28682b0b28682b0b28682b0b28682b0b28682b0b28681b382b0b286a0b3b08382b0a6b893b882b6b28682b0b896b286b08382b096b8b896b0839083ba7396b8a3b893b8b8964391b13091306130 0 11 (100318847772593) box11663_2_gram103 box11663_2_gram104
private theorem box11663_2_gram102_checked : box11663_2_gram102.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram101_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram102_run box11663_2_gram102_left_eq box11663_2_gram102_right_eq box11663_2_gram103_checked box11663_2_gram104_checked

private def box11663_2_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram101_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_2_gram105_run0 : Option (Grid 12) := box11663_2_gram105_run0Rows.map Grid.ofRows
private theorem box11663_2_gram105_run0_eq : (box11663_2_gram101_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_2_gram105_run0 := by decide +kernel

private theorem box11663_2_gram105_run : box11663_2_gram101_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_2_gram105_run0 :=
  box11663_2_gram105_run0_eq

def box11663_2_gram105 : Tree 12 := .close 1 0xb083
private theorem box11663_2_gram105_checked : box11663_2_gram105.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram101_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram105_run (by decide +kernel)

def box11663_2_gram101 : Tree 12 := .split 19 0x9380b260609890b6b08390836032326096b893b860b8b896b08396b8b896a07396b8b89696b8 3 11 (140047555323911) box11663_2_gram102 box11663_2_gram105
private theorem box11663_2_gram101_checked : box11663_2_gram101.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram95_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram101_run box11663_2_gram101_left_eq box11663_2_gram101_right_eq box11663_2_gram102_checked box11663_2_gram105_checked

def box11663_2_gram95 : Tree 12 := .split 3 0x96b870b3b830 8 11 (-64780546543971) box11663_2_gram96 box11663_2_gram101
private theorem box11663_2_gram95_checked : box11663_2_gram95.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram94_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram95_run box11663_2_gram95_left_eq box11663_2_gram95_right_eq box11663_2_gram96_checked box11663_2_gram101_checked

private theorem box11663_2_gram106_run : box11663_2_gram94_right.bind (run row11663Orientation.signs 0 0x0) = box11663_2_gram94_right :=
  run_from_zero row11663Orientation.signs 0 box11663_2_gram94_right

private def box11663_2_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram94_right 0 0 8 11 (-75930341216320) false).map Grid.toRows)
private def box11663_2_gram106_left : Option (Grid 12) := box11663_2_gram106_leftRows.map Grid.ofRows
private theorem box11663_2_gram106_left_eq : splitChild? row11663Orientation.signs box11663_2_gram94_right 0 0 8 11 (-75930341216320) false = box11663_2_gram106_left := by decide +kernel

private def box11663_2_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram94_right 0 0 8 11 (-75930341216320) true).map Grid.toRows)
private def box11663_2_gram106_right : Option (Grid 12) := box11663_2_gram106_rightRows.map Grid.ofRows
private theorem box11663_2_gram106_right_eq : splitChild? row11663Orientation.signs box11663_2_gram94_right 0 0 8 11 (-75930341216320) true = box11663_2_gram106_right := by decide +kernel

private def box11663_2_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram106_left.bind (run row11663Orientation.signs 12 0x7083b3a787b376b3a3b8b3a7b863a3b882b6b386ba83b863))).map Grid.toRows)
private def box11663_2_gram107_run0 : Option (Grid 12) := box11663_2_gram107_run0Rows.map Grid.ofRows
private theorem box11663_2_gram107_run0_eq : (box11663_2_gram106_left.bind (run row11663Orientation.signs 12 0x7083b3a787b376b3a3b8b3a7b863a3b882b6b386ba83b863)) = box11663_2_gram107_run0 := by decide +kernel

private theorem box11663_2_gram107_run : box11663_2_gram106_left.bind (run row11663Orientation.signs 12 0x7083b3a787b376b3a3b8b3a7b863a3b882b6b386ba83b863) = box11663_2_gram107_run0 :=
  box11663_2_gram107_run0_eq

private def box11663_2_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram107_run0 0 0 0 11 (166224890194741) false).map Grid.toRows)
private def box11663_2_gram107_left : Option (Grid 12) := box11663_2_gram107_leftRows.map Grid.ofRows
private theorem box11663_2_gram107_left_eq : splitChild? row11663Orientation.signs box11663_2_gram107_run0 0 0 0 11 (166224890194741) false = box11663_2_gram107_left := by decide +kernel

private def box11663_2_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram107_run0 0 0 0 11 (166224890194741) true).map Grid.toRows)
private def box11663_2_gram107_right : Option (Grid 12) := box11663_2_gram107_rightRows.map Grid.ofRows
private theorem box11663_2_gram107_right_eq : splitChild? row11663Orientation.signs box11663_2_gram107_run0 0 0 0 11 (166224890194741) true = box11663_2_gram107_right := by decide +kernel

private def box11663_2_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram107_left.bind (run row11663Orientation.signs 4 0x60b770b3603232b0))).map Grid.toRows)
private def box11663_2_gram108_run0 : Option (Grid 12) := box11663_2_gram108_run0Rows.map Grid.ofRows
private theorem box11663_2_gram108_run0_eq : (box11663_2_gram107_left.bind (run row11663Orientation.signs 4 0x60b770b3603232b0)) = box11663_2_gram108_run0 := by decide +kernel

private theorem box11663_2_gram108_run : box11663_2_gram107_left.bind (run row11663Orientation.signs 4 0x60b770b3603232b0) = box11663_2_gram108_run0 :=
  box11663_2_gram108_run0_eq

private def box11663_2_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram108_run0 0 0 8 11 (-103652961602355) false).map Grid.toRows)
private def box11663_2_gram108_left : Option (Grid 12) := box11663_2_gram108_leftRows.map Grid.ofRows
private theorem box11663_2_gram108_left_eq : splitChild? row11663Orientation.signs box11663_2_gram108_run0 0 0 8 11 (-103652961602355) false = box11663_2_gram108_left := by decide +kernel

private def box11663_2_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram108_run0 0 0 8 11 (-103652961602355) true).map Grid.toRows)
private def box11663_2_gram108_right : Option (Grid 12) := box11663_2_gram108_rightRows.map Grid.ofRows
private theorem box11663_2_gram108_right_eq : splitChild? row11663Orientation.signs box11663_2_gram108_run0 0 0 8 11 (-103652961602355) true = box11663_2_gram108_right := by decide +kernel

private def box11663_2_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram108_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_2_gram109_run0 : Option (Grid 12) := box11663_2_gram109_run0Rows.map Grid.ofRows
private theorem box11663_2_gram109_run0_eq : (box11663_2_gram108_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_2_gram109_run0 := by decide +kernel

private theorem box11663_2_gram109_run : box11663_2_gram108_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_2_gram109_run0 :=
  box11663_2_gram109_run0_eq

def box11663_2_gram109 : Tree 12 := .close 1 0xb083
private theorem box11663_2_gram109_checked : box11663_2_gram109.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram108_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram109_run (by decide +kernel)

private def box11663_2_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram108_right.bind (run row11663Orientation.signs 24 0x60b880b6609890b6609890b6609890b6a073609890b6609890b681b3603232b0b1306098b3a790b6908396b8a3b893b8))).map Grid.toRows)
private def box11663_2_gram110_run0 : Option (Grid 12) := box11663_2_gram110_run0Rows.map Grid.ofRows
private theorem box11663_2_gram110_run0_eq : (box11663_2_gram108_right.bind (run row11663Orientation.signs 24 0x60b880b6609890b6609890b6609890b6a073609890b6609890b681b3603232b0b1306098b3a790b6908396b8a3b893b8)) = box11663_2_gram110_run0 := by decide +kernel

private theorem box11663_2_gram110_run : box11663_2_gram108_right.bind (run row11663Orientation.signs 24 0x60b880b6609890b6609890b6609890b6a073609890b6609890b681b3603232b0b1306098b3a790b6908396b8a3b893b8) = box11663_2_gram110_run0 :=
  box11663_2_gram110_run0_eq

private def box11663_2_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram110_run0 0 0 3 11 (134867384544629) false).map Grid.toRows)
private def box11663_2_gram110_left : Option (Grid 12) := box11663_2_gram110_leftRows.map Grid.ofRows
private theorem box11663_2_gram110_left_eq : splitChild? row11663Orientation.signs box11663_2_gram110_run0 0 0 3 11 (134867384544629) false = box11663_2_gram110_left := by decide +kernel

private def box11663_2_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram110_run0 0 0 3 11 (134867384544629) true).map Grid.toRows)
private def box11663_2_gram110_right : Option (Grid 12) := box11663_2_gram110_rightRows.map Grid.ofRows
private theorem box11663_2_gram110_right_eq : splitChild? row11663Orientation.signs box11663_2_gram110_run0 0 0 3 11 (134867384544629) true = box11663_2_gram110_right := by decide +kernel

private def box11663_2_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram110_left.bind (run row11663Orientation.signs 32 0xa054a4934063a943504343924062a452934253425042928642a5a4936493a083426340636032a27143618231403193218130213032106198609853a792b680b6b28672b36493a1837163216392436432613260324361904182314031752193214321402181302130321064b990b8619892b680b6b28642a5519472b3429321639243643261326032a271823193214321b430813021303210619892b680b6b28642a572b364934293a18371632163924361326032a27182314031432181302130321090ba619892b680b6b28642a572b34293a183a08371632163613260324391a2718231813021303210619892b680b6b28672b3a1837163216361326032823181302130321080b6b2862163603282312130321091b86198216381302130619880b6603232b0b280813080b6b2637263603232b091ba76b3a183ba73b26332b0b260b1306130))).map Grid.toRows)
private def box11663_2_gram111_run0 : Option (Grid 12) := box11663_2_gram111_run0Rows.map Grid.ofRows
private theorem box11663_2_gram111_run0_eq : (box11663_2_gram110_left.bind (run row11663Orientation.signs 32 0xa054a4934063a943504343924062a452934253425042928642a5a4936493a083426340636032a27143618231403193218130213032106198609853a792b680b6b28672b36493a1837163216392436432613260324361904182314031752193214321402181302130321064b990b8619892b680b6b28642a5519472b3429321639243643261326032a271823193214321b430813021303210619892b680b6b28642a572b364934293a18371632163924361326032a27182314031432181302130321090ba619892b680b6b28642a572b34293a183a08371632163613260324391a2718231813021303210619892b680b6b28672b3a1837163216361326032823181302130321080b6b2862163603282312130321091b86198216381302130619880b6603232b0b280813080b6b2637263603232b091ba76b3a183ba73b26332b0b260b1306130)) = box11663_2_gram111_run0 := by decide +kernel

private def box11663_2_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram111_run0.bind (run row11663Orientation.signs 32 0xa054a4934063a943504343924062a452934253425042928642a5a4936493a083426340636032a27143618231403193218130213032106198609853a792b680b6b28672b36493a1837163216392436432613260324361904182314031752193214321402181302130321064b990b8619892b680b6b28642a5519472b3429321639243643261326032a271823193214321b430813021303210619892b680b6b28642a572b364934293a18371632163924361326032a27182314031432181302130321090ba619892b680b6b28642a572b34293a183a08371632163613260324391a2718231813021303210619892b680b6b28672b3a18371632163613260328231813021303210))).map Grid.toRows)
private def box11663_2_gram111_run32 : Option (Grid 12) := box11663_2_gram111_run32Rows.map Grid.ofRows
private theorem box11663_2_gram111_run32_eq : (box11663_2_gram111_run0.bind (run row11663Orientation.signs 32 0xa054a4934063a943504343924062a452934253425042928642a5a4936493a083426340636032a27143618231403193218130213032106198609853a792b680b6b28672b36493a1837163216392436432613260324361904182314031752193214321402181302130321064b990b8619892b680b6b28642a5519472b3429321639243643261326032a271823193214321b430813021303210619892b680b6b28642a572b364934293a18371632163924361326032a27182314031432181302130321090ba619892b680b6b28642a572b34293a183a08371632163613260324391a2718231813021303210619892b680b6b28672b3a18371632163613260328231813021303210)) = box11663_2_gram111_run32 := by decide +kernel

private def box11663_2_gram111_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram111_run32.bind (run row11663Orientation.signs 32 0xa054a4934063a943504343924062a452934253425042928642a5a4936493a083426340636032a27143618231403193218130213032106198609853a792b680b6b28672b36493a1837163216392436432613260324361904182314031752193214321402181302130321064b990b8619892b680b6b28642a5519472b3429321639243643261326032a271823193214321b430813021303210619892b680b6b28642a572b364934293a18371632163924361326032a27182314031432181302130321090ba6198))).map Grid.toRows)
private def box11663_2_gram111_run64 : Option (Grid 12) := box11663_2_gram111_run64Rows.map Grid.ofRows
private theorem box11663_2_gram111_run64_eq : (box11663_2_gram111_run32.bind (run row11663Orientation.signs 32 0xa054a4934063a943504343924062a452934253425042928642a5a4936493a083426340636032a27143618231403193218130213032106198609853a792b680b6b28672b36493a1837163216392436432613260324361904182314031752193214321402181302130321064b990b8619892b680b6b28642a5519472b3429321639243643261326032a271823193214321b430813021303210619892b680b6b28642a572b364934293a18371632163924361326032a27182314031432181302130321090ba6198)) = box11663_2_gram111_run64 := by decide +kernel

private def box11663_2_gram111_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram111_run64.bind (run row11663Orientation.signs 32 0xa054a4934063a943504343924062a452934253425042928642a5a4936493a083426340636032a27143618231403193218130213032106198609853a792b680b6b28672b36493a1837163216392436432613260324361904182314031752193214321402181302130321064b990b8619892b680b6b28642a5519472b342932163924364326132))).map Grid.toRows)
private def box11663_2_gram111_run96 : Option (Grid 12) := box11663_2_gram111_run96Rows.map Grid.ofRows
private theorem box11663_2_gram111_run96_eq : (box11663_2_gram111_run64.bind (run row11663Orientation.signs 32 0xa054a4934063a943504343924062a452934253425042928642a5a4936493a083426340636032a27143618231403193218130213032106198609853a792b680b6b28672b36493a1837163216392436432613260324361904182314031752193214321402181302130321064b990b8619892b680b6b28642a5519472b342932163924364326132)) = box11663_2_gram111_run96 := by decide +kernel

private def box11663_2_gram111_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram111_run96.bind (run row11663Orientation.signs 32 0xa054a4934063a943504343924062a452934253425042928642a5a4936493a083426340636032a27143618231403193218130213032106198609853a792b680b6b28672b36493))).map Grid.toRows)
private def box11663_2_gram111_run128 : Option (Grid 12) := box11663_2_gram111_run128Rows.map Grid.ofRows
private theorem box11663_2_gram111_run128_eq : (box11663_2_gram111_run96.bind (run row11663Orientation.signs 32 0xa054a4934063a943504343924062a452934253425042928642a5a4936493a083426340636032a27143618231403193218130213032106198609853a792b680b6b28672b36493)) = box11663_2_gram111_run128 := by decide +kernel

private def box11663_2_gram111_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram111_run128.bind (run row11663Orientation.signs 3 0xa054a4934063))).map Grid.toRows)
private def box11663_2_gram111_run160 : Option (Grid 12) := box11663_2_gram111_run160Rows.map Grid.ofRows
private theorem box11663_2_gram111_run160_eq : (box11663_2_gram111_run128.bind (run row11663Orientation.signs 3 0xa054a4934063)) = box11663_2_gram111_run160 := by decide +kernel

private theorem box11663_2_gram111_run : box11663_2_gram110_left.bind (run row11663Orientation.signs 163 0xa054a4934063a943504343924062a452934253425042928642a5a4936493a083426340636032a27143618231403193218130213032106198609853a792b680b6b28672b36493a1837163216392436432613260324361904182314031752193214321402181302130321064b990b8619892b680b6b28642a5519472b3429321639243643261326032a271823193214321b430813021303210619892b680b6b28642a572b364934293a18371632163924361326032a27182314031432181302130321090ba619892b680b6b28642a572b34293a183a08371632163613260324391a2718231813021303210619892b680b6b28672b3a1837163216361326032823181302130321080b6b2862163603282312130321091b86198216381302130619880b6603232b0b280813080b6b2637263603232b091ba76b3a183ba73b26332b0b260b1306130) = box11663_2_gram111_run160 :=
  run_from_eq row11663Orientation.signs 32 131 0xa054a4934063a943504343924062a452934253425042928642a5a4936493a083426340636032a27143618231403193218130213032106198609853a792b680b6b28672b36493a1837163216392436432613260324361904182314031752193214321402181302130321064b990b8619892b680b6b28642a5519472b3429321639243643261326032a271823193214321b430813021303210619892b680b6b28642a572b364934293a18371632163924361326032a27182314031432181302130321090ba619892b680b6b28642a572b34293a183a08371632163613260324391a2718231813021303210619892b680b6b28672b3a1837163216361326032823181302130321080b6b2862163603282312130321091b86198216381302130619880b6603232b0b280813080b6b2637263603232b091ba76b3a183ba73b26332b0b260b1306130 box11663_2_gram111_run0_eq (run_from_eq row11663Orientation.signs 32 99 0xa054a4934063a943504343924062a452934253425042928642a5a4936493a083426340636032a27143618231403193218130213032106198609853a792b680b6b28672b36493a1837163216392436432613260324361904182314031752193214321402181302130321064b990b8619892b680b6b28642a5519472b3429321639243643261326032a271823193214321b430813021303210619892b680b6b28642a572b364934293a18371632163924361326032a27182314031432181302130321090ba619892b680b6b28642a572b34293a183a08371632163613260324391a2718231813021303210619892b680b6b28672b3a18371632163613260328231813021303210 box11663_2_gram111_run32_eq (run_from_eq row11663Orientation.signs 32 67 0xa054a4934063a943504343924062a452934253425042928642a5a4936493a083426340636032a27143618231403193218130213032106198609853a792b680b6b28672b36493a1837163216392436432613260324361904182314031752193214321402181302130321064b990b8619892b680b6b28642a5519472b3429321639243643261326032a271823193214321b430813021303210619892b680b6b28642a572b364934293a18371632163924361326032a27182314031432181302130321090ba6198 box11663_2_gram111_run64_eq (run_from_eq row11663Orientation.signs 32 35 0xa054a4934063a943504343924062a452934253425042928642a5a4936493a083426340636032a27143618231403193218130213032106198609853a792b680b6b28672b36493a1837163216392436432613260324361904182314031752193214321402181302130321064b990b8619892b680b6b28642a5519472b342932163924364326132 box11663_2_gram111_run96_eq (run_from_eq row11663Orientation.signs 32 3 0xa054a4934063a943504343924062a452934253425042928642a5a4936493a083426340636032a27143618231403193218130213032106198609853a792b680b6b28672b36493 box11663_2_gram111_run128_eq (box11663_2_gram111_run160_eq)))))

def box11663_2_gram111 : Tree 12 := .close 163 0xa054a4934063a943504343924062a452934253425042928642a5a4936493a083426340636032a27143618231403193218130213032106198609853a792b680b6b28672b36493a1837163216392436432613260324361904182314031752193214321402181302130321064b990b8619892b680b6b28642a5519472b3429321639243643261326032a271823193214321b430813021303210619892b680b6b28642a572b364934293a18371632163924361326032a27182314031432181302130321090ba619892b680b6b28642a572b34293a183a08371632163613260324391a2718231813021303210619892b680b6b28672b3a1837163216361326032823181302130321080b6b2862163603282312130321091b86198216381302130619880b6603232b0b280813080b6b2637263603232b091ba76b3a183ba73b26332b0b260b1306130
private theorem box11663_2_gram111_checked : box11663_2_gram111.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram110_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram111_run (by decide +kernel)

private def box11663_2_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram110_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_2_gram112_run0 : Option (Grid 12) := box11663_2_gram112_run0Rows.map Grid.ofRows
private theorem box11663_2_gram112_run0_eq : (box11663_2_gram110_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_2_gram112_run0 := by decide +kernel

private theorem box11663_2_gram112_run : box11663_2_gram110_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_2_gram112_run0 :=
  box11663_2_gram112_run0_eq

def box11663_2_gram112 : Tree 12 := .close 1 0xb083
private theorem box11663_2_gram112_checked : box11663_2_gram112.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram110_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram112_run (by decide +kernel)

def box11663_2_gram110 : Tree 12 := .split 24 0x60b880b6609890b6609890b6609890b6a073609890b6609890b681b3603232b0b1306098b3a790b6908396b8a3b893b8 3 11 (134867384544629) box11663_2_gram111 box11663_2_gram112
private theorem box11663_2_gram110_checked : box11663_2_gram110.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram108_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram110_run box11663_2_gram110_left_eq box11663_2_gram110_right_eq box11663_2_gram111_checked box11663_2_gram112_checked

def box11663_2_gram108 : Tree 12 := .split 4 0x60b770b3603232b0 8 11 (-103652961602355) box11663_2_gram109 box11663_2_gram110
private theorem box11663_2_gram108_checked : box11663_2_gram108.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram107_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram108_run box11663_2_gram108_left_eq box11663_2_gram108_right_eq box11663_2_gram109_checked box11663_2_gram110_checked

private theorem box11663_2_gram113_run : box11663_2_gram107_right.bind (run row11663Orientation.signs 0 0x0) = box11663_2_gram107_right :=
  run_from_zero row11663Orientation.signs 0 box11663_2_gram107_right

private def box11663_2_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram107_right 0 0 8 11 (-103652961602355) false).map Grid.toRows)
private def box11663_2_gram113_left : Option (Grid 12) := box11663_2_gram113_leftRows.map Grid.ofRows
private theorem box11663_2_gram113_left_eq : splitChild? row11663Orientation.signs box11663_2_gram107_right 0 0 8 11 (-103652961602355) false = box11663_2_gram113_left := by decide +kernel

private def box11663_2_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram107_right 0 0 8 11 (-103652961602355) true).map Grid.toRows)
private def box11663_2_gram113_right : Option (Grid 12) := box11663_2_gram113_rightRows.map Grid.ofRows
private theorem box11663_2_gram113_right_eq : splitChild? row11663Orientation.signs box11663_2_gram107_right 0 0 8 11 (-103652961602355) true = box11663_2_gram113_right := by decide +kernel

private def box11663_2_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram113_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_2_gram114_run0 : Option (Grid 12) := box11663_2_gram114_run0Rows.map Grid.ofRows
private theorem box11663_2_gram114_run0_eq : (box11663_2_gram113_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_2_gram114_run0 := by decide +kernel

private theorem box11663_2_gram114_run : box11663_2_gram113_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_2_gram114_run0 :=
  box11663_2_gram114_run0_eq

def box11663_2_gram114 : Tree 12 := .close 1 0xb083
private theorem box11663_2_gram114_checked : box11663_2_gram114.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram113_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram114_run (by decide +kernel)

private def box11663_2_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram113_right.bind (run row11663Orientation.signs 1 0x2130))).map Grid.toRows)
private def box11663_2_gram115_run0 : Option (Grid 12) := box11663_2_gram115_run0Rows.map Grid.ofRows
private theorem box11663_2_gram115_run0_eq : (box11663_2_gram113_right.bind (run row11663Orientation.signs 1 0x2130)) = box11663_2_gram115_run0 := by decide +kernel

private theorem box11663_2_gram115_run : box11663_2_gram113_right.bind (run row11663Orientation.signs 1 0x2130) = box11663_2_gram115_run0 :=
  box11663_2_gram115_run0_eq

private def box11663_2_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram115_run0 0 0 3 11 (136138644782800) false).map Grid.toRows)
private def box11663_2_gram115_left : Option (Grid 12) := box11663_2_gram115_leftRows.map Grid.ofRows
private theorem box11663_2_gram115_left_eq : splitChild? row11663Orientation.signs box11663_2_gram115_run0 0 0 3 11 (136138644782800) false = box11663_2_gram115_left := by decide +kernel

private def box11663_2_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram115_run0 0 0 3 11 (136138644782800) true).map Grid.toRows)
private def box11663_2_gram115_right : Option (Grid 12) := box11663_2_gram115_rightRows.map Grid.ofRows
private theorem box11663_2_gram115_right_eq : splitChild? row11663Orientation.signs box11663_2_gram115_run0 0 0 3 11 (136138644782800) true = box11663_2_gram115_right := by decide +kernel

private def box11663_2_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram115_left.bind (run row11663Orientation.signs 14 0x832121303210218381322130321021b882b681b3b26332b0b230b130))).map Grid.toRows)
private def box11663_2_gram116_run0 : Option (Grid 12) := box11663_2_gram116_run0Rows.map Grid.ofRows
private theorem box11663_2_gram116_run0_eq : (box11663_2_gram115_left.bind (run row11663Orientation.signs 14 0x832121303210218381322130321021b882b681b3b26332b0b230b130)) = box11663_2_gram116_run0 := by decide +kernel

private theorem box11663_2_gram116_run : box11663_2_gram115_left.bind (run row11663Orientation.signs 14 0x832121303210218381322130321021b882b681b3b26332b0b230b130) = box11663_2_gram116_run0 :=
  box11663_2_gram116_run0_eq

def box11663_2_gram116 : Tree 12 := .close 14 0x832121303210218381322130321021b882b681b3b26332b0b230b130
private theorem box11663_2_gram116_checked : box11663_2_gram116.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram115_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram116_run (by decide +kernel)

private def box11663_2_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram115_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_2_gram117_run0 : Option (Grid 12) := box11663_2_gram117_run0Rows.map Grid.ofRows
private theorem box11663_2_gram117_run0_eq : (box11663_2_gram115_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_2_gram117_run0 := by decide +kernel

private theorem box11663_2_gram117_run : box11663_2_gram115_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_2_gram117_run0 :=
  box11663_2_gram117_run0_eq

def box11663_2_gram117 : Tree 12 := .close 1 0xb083
private theorem box11663_2_gram117_checked : box11663_2_gram117.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram115_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram117_run (by decide +kernel)

def box11663_2_gram115 : Tree 12 := .split 1 0x2130 3 11 (136138644782800) box11663_2_gram116 box11663_2_gram117
private theorem box11663_2_gram115_checked : box11663_2_gram115.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram113_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram115_run box11663_2_gram115_left_eq box11663_2_gram115_right_eq box11663_2_gram116_checked box11663_2_gram117_checked

def box11663_2_gram113 : Tree 12 := .split 0 0x0 8 11 (-103652961602355) box11663_2_gram114 box11663_2_gram115
private theorem box11663_2_gram113_checked : box11663_2_gram113.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram107_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram113_run box11663_2_gram113_left_eq box11663_2_gram113_right_eq box11663_2_gram114_checked box11663_2_gram115_checked

def box11663_2_gram107 : Tree 12 := .split 12 0x7083b3a787b376b3a3b8b3a7b863a3b882b6b386ba83b863 0 11 (166224890194741) box11663_2_gram108 box11663_2_gram113
private theorem box11663_2_gram107_checked : box11663_2_gram107.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram106_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram107_run box11663_2_gram107_left_eq box11663_2_gram107_right_eq box11663_2_gram108_checked box11663_2_gram113_checked

private theorem box11663_2_gram118_run : box11663_2_gram106_right.bind (run row11663Orientation.signs 0 0x0) = box11663_2_gram106_right :=
  run_from_zero row11663Orientation.signs 0 box11663_2_gram106_right

private def box11663_2_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram106_right 0 0 3 11 (157610525625455) false).map Grid.toRows)
private def box11663_2_gram118_left : Option (Grid 12) := box11663_2_gram118_leftRows.map Grid.ofRows
private theorem box11663_2_gram118_left_eq : splitChild? row11663Orientation.signs box11663_2_gram106_right 0 0 3 11 (157610525625455) false = box11663_2_gram118_left := by decide +kernel

private def box11663_2_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram106_right 0 0 3 11 (157610525625455) true).map Grid.toRows)
private def box11663_2_gram118_right : Option (Grid 12) := box11663_2_gram118_rightRows.map Grid.ofRows
private theorem box11663_2_gram118_right_eq : splitChild? row11663Orientation.signs box11663_2_gram106_right 0 0 3 11 (157610525625455) true = box11663_2_gram118_right := by decide +kernel

private theorem box11663_2_gram119_run : box11663_2_gram118_left.bind (run row11663Orientation.signs 0 0x0) = box11663_2_gram118_left :=
  run_from_zero row11663Orientation.signs 0 box11663_2_gram118_left

private def box11663_2_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram118_left 0 0 0 11 (166224890194741) false).map Grid.toRows)
private def box11663_2_gram119_left : Option (Grid 12) := box11663_2_gram119_leftRows.map Grid.ofRows
private theorem box11663_2_gram119_left_eq : splitChild? row11663Orientation.signs box11663_2_gram118_left 0 0 0 11 (166224890194741) false = box11663_2_gram119_left := by decide +kernel

private def box11663_2_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram118_left 0 0 0 11 (166224890194741) true).map Grid.toRows)
private def box11663_2_gram119_right : Option (Grid 12) := box11663_2_gram119_rightRows.map Grid.ofRows
private theorem box11663_2_gram119_right_eq : splitChild? row11663Orientation.signs box11663_2_gram118_left 0 0 0 11 (166224890194741) true = box11663_2_gram119_right := by decide +kernel

private theorem box11663_2_gram120_run : box11663_2_gram119_left.bind (run row11663Orientation.signs 0 0x0) = box11663_2_gram119_left :=
  run_from_zero row11663Orientation.signs 0 box11663_2_gram119_left

private def box11663_2_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram119_left 0 0 8 11 (-48742144292314) false).map Grid.toRows)
private def box11663_2_gram120_left : Option (Grid 12) := box11663_2_gram120_leftRows.map Grid.ofRows
private theorem box11663_2_gram120_left_eq : splitChild? row11663Orientation.signs box11663_2_gram119_left 0 0 8 11 (-48742144292314) false = box11663_2_gram120_left := by decide +kernel

private def box11663_2_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram119_left 0 0 8 11 (-48742144292314) true).map Grid.toRows)
private def box11663_2_gram120_right : Option (Grid 12) := box11663_2_gram120_rightRows.map Grid.ofRows
private theorem box11663_2_gram120_right_eq : splitChild? row11663Orientation.signs box11663_2_gram119_left 0 0 8 11 (-48742144292314) true = box11663_2_gram120_right := by decide +kernel

private def box11663_2_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram120_left.bind (run row11663Orientation.signs 3 0x96b893b882b6))).map Grid.toRows)
private def box11663_2_gram121_run0 : Option (Grid 12) := box11663_2_gram121_run0Rows.map Grid.ofRows
private theorem box11663_2_gram121_run0_eq : (box11663_2_gram120_left.bind (run row11663Orientation.signs 3 0x96b893b882b6)) = box11663_2_gram121_run0 := by decide +kernel

private theorem box11663_2_gram121_run : box11663_2_gram120_left.bind (run row11663Orientation.signs 3 0x96b893b882b6) = box11663_2_gram121_run0 :=
  box11663_2_gram121_run0_eq

private def box11663_2_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram121_run0 0 0 3 11 (133967693008527) false).map Grid.toRows)
private def box11663_2_gram121_left : Option (Grid 12) := box11663_2_gram121_leftRows.map Grid.ofRows
private theorem box11663_2_gram121_left_eq : splitChild? row11663Orientation.signs box11663_2_gram121_run0 0 0 3 11 (133967693008527) false = box11663_2_gram121_left := by decide +kernel

private def box11663_2_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram121_run0 0 0 3 11 (133967693008527) true).map Grid.toRows)
private def box11663_2_gram121_right : Option (Grid 12) := box11663_2_gram121_rightRows.map Grid.ofRows
private theorem box11663_2_gram121_right_eq : splitChild? row11663Orientation.signs box11663_2_gram121_run0 0 0 3 11 (133967693008527) true = box11663_2_gram121_right := by decide +kernel

private def box11663_2_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram121_left.bind (run row11663Orientation.signs 21 0xb26332b0609892b690b6b26332b06098b26332b06130b26332b0213090b8b26332b090b676b3b26332b0))).map Grid.toRows)
private def box11663_2_gram122_run0 : Option (Grid 12) := box11663_2_gram122_run0Rows.map Grid.ofRows
private theorem box11663_2_gram122_run0_eq : (box11663_2_gram121_left.bind (run row11663Orientation.signs 21 0xb26332b0609892b690b6b26332b06098b26332b06130b26332b0213090b8b26332b090b676b3b26332b0)) = box11663_2_gram122_run0 := by decide +kernel

private theorem box11663_2_gram122_run : box11663_2_gram121_left.bind (run row11663Orientation.signs 21 0xb26332b0609892b690b6b26332b06098b26332b06130b26332b0213090b8b26332b090b676b3b26332b0) = box11663_2_gram122_run0 :=
  box11663_2_gram122_run0_eq

private def box11663_2_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram122_run0 0 0 0 11 (146889239862455) false).map Grid.toRows)
private def box11663_2_gram122_left : Option (Grid 12) := box11663_2_gram122_leftRows.map Grid.ofRows
private theorem box11663_2_gram122_left_eq : splitChild? row11663Orientation.signs box11663_2_gram122_run0 0 0 0 11 (146889239862455) false = box11663_2_gram122_left := by decide +kernel

private def box11663_2_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram122_run0 0 0 0 11 (146889239862455) true).map Grid.toRows)
private def box11663_2_gram122_right : Option (Grid 12) := box11663_2_gram122_rightRows.map Grid.ofRows
private theorem box11663_2_gram122_right_eq : splitChild? row11663Orientation.signs box11663_2_gram122_run0 0 0 0 11 (146889239862455) true = box11663_2_gram122_right := by decide +kernel

private def box11663_2_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram122_left.bind (run row11663Orientation.signs 32 0x43929241932142a5a293429392632163a39293214321a4909380619890b6a07392632163a392a09291324031932143219380213090b86198609890b680b642a5a2939263913260324391932132b093802130a0b890b8609890b680b6b2869286a3929132603282b032b090b8609890b680b6b286928681b370b3603282b032b0b130))).map Grid.toRows)
private def box11663_2_gram123_run0 : Option (Grid 12) := box11663_2_gram123_run0Rows.map Grid.ofRows
private theorem box11663_2_gram123_run0_eq : (box11663_2_gram122_left.bind (run row11663Orientation.signs 32 0x43929241932142a5a293429392632163a39293214321a4909380619890b6a07392632163a392a09291324031932143219380213090b86198609890b680b642a5a2939263913260324391932132b093802130a0b890b8609890b680b6b2869286a3929132603282b032b090b8609890b680b6b286928681b370b3603282b032b0b130)) = box11663_2_gram123_run0 := by decide +kernel

private def box11663_2_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram123_run0.bind (run row11663Orientation.signs 32 0x43929241932142a5a293429392632163a39293214321a4909380619890b6a07392632163a392a09291324031932143219380213090b86198609890b680b642a5a293))).map Grid.toRows)
private def box11663_2_gram123_run32 : Option (Grid 12) := box11663_2_gram123_run32Rows.map Grid.ofRows
private theorem box11663_2_gram123_run32_eq : (box11663_2_gram123_run0.bind (run row11663Orientation.signs 32 0x43929241932142a5a293429392632163a39293214321a4909380619890b6a07392632163a392a09291324031932143219380213090b86198609890b680b642a5a293)) = box11663_2_gram123_run32 := by decide +kernel

private def box11663_2_gram123_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram123_run32.bind (run row11663Orientation.signs 1 0x4392))).map Grid.toRows)
private def box11663_2_gram123_run64 : Option (Grid 12) := box11663_2_gram123_run64Rows.map Grid.ofRows
private theorem box11663_2_gram123_run64_eq : (box11663_2_gram123_run32.bind (run row11663Orientation.signs 1 0x4392)) = box11663_2_gram123_run64 := by decide +kernel

private theorem box11663_2_gram123_run : box11663_2_gram122_left.bind (run row11663Orientation.signs 65 0x43929241932142a5a293429392632163a39293214321a4909380619890b6a07392632163a392a09291324031932143219380213090b86198609890b680b642a5a2939263913260324391932132b093802130a0b890b8609890b680b6b2869286a3929132603282b032b090b8609890b680b6b286928681b370b3603282b032b0b130) = box11663_2_gram123_run64 :=
  run_from_eq row11663Orientation.signs 32 33 0x43929241932142a5a293429392632163a39293214321a4909380619890b6a07392632163a392a09291324031932143219380213090b86198609890b680b642a5a2939263913260324391932132b093802130a0b890b8609890b680b6b2869286a3929132603282b032b090b8609890b680b6b286928681b370b3603282b032b0b130 box11663_2_gram123_run0_eq (run_from_eq row11663Orientation.signs 32 1 0x43929241932142a5a293429392632163a39293214321a4909380619890b6a07392632163a392a09291324031932143219380213090b86198609890b680b642a5a293 box11663_2_gram123_run32_eq (box11663_2_gram123_run64_eq))

def box11663_2_gram123 : Tree 12 := .close 65 0x43929241932142a5a293429392632163a39293214321a4909380619890b6a07392632163a392a09291324031932143219380213090b86198609890b680b642a5a2939263913260324391932132b093802130a0b890b8609890b680b6b2869286a3929132603282b032b090b8609890b680b6b286928681b370b3603282b032b0b130
private theorem box11663_2_gram123_checked : box11663_2_gram123.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram122_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram123_run (by decide +kernel)

private def box11663_2_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram122_right.bind (run row11663Orientation.signs 32 0x4362435253a742a5a4936493a2934293a39275219321432132b09380213090b892b690b680b642a5519472b3a29342932183b263a392913260324391932132b0213021b860b892b682b672b680b681b3b26372639132603232b0b230b130))).map Grid.toRows)
private def box11663_2_gram124_run0 : Option (Grid 12) := box11663_2_gram124_run0Rows.map Grid.ofRows
private theorem box11663_2_gram124_run0_eq : (box11663_2_gram122_right.bind (run row11663Orientation.signs 32 0x4362435253a742a5a4936493a2934293a39275219321432132b09380213090b892b690b680b642a5519472b3a29342932183b263a392913260324391932132b0213021b860b892b682b672b680b681b3b26372639132603232b0b230b130)) = box11663_2_gram124_run0 := by decide +kernel

private def box11663_2_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram124_run0.bind (run row11663Orientation.signs 15 0x4362435253a742a5a4936493a2934293a39275219321432132b093802130))).map Grid.toRows)
private def box11663_2_gram124_run32 : Option (Grid 12) := box11663_2_gram124_run32Rows.map Grid.ofRows
private theorem box11663_2_gram124_run32_eq : (box11663_2_gram124_run0.bind (run row11663Orientation.signs 15 0x4362435253a742a5a4936493a2934293a39275219321432132b093802130)) = box11663_2_gram124_run32 := by decide +kernel

private theorem box11663_2_gram124_run : box11663_2_gram122_right.bind (run row11663Orientation.signs 47 0x4362435253a742a5a4936493a2934293a39275219321432132b09380213090b892b690b680b642a5519472b3a29342932183b263a392913260324391932132b0213021b860b892b682b672b680b681b3b26372639132603232b0b230b130) = box11663_2_gram124_run32 :=
  run_from_eq row11663Orientation.signs 32 15 0x4362435253a742a5a4936493a2934293a39275219321432132b09380213090b892b690b680b642a5519472b3a29342932183b263a392913260324391932132b0213021b860b892b682b672b680b681b3b26372639132603232b0b230b130 box11663_2_gram124_run0_eq (box11663_2_gram124_run32_eq)

def box11663_2_gram124 : Tree 12 := .close 47 0x4362435253a742a5a4936493a2934293a39275219321432132b09380213090b892b690b680b642a5519472b3a29342932183b263a392913260324391932132b0213021b860b892b682b672b680b681b3b26372639132603232b0b230b130
private theorem box11663_2_gram124_checked : box11663_2_gram124.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram122_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram124_run (by decide +kernel)

def box11663_2_gram122 : Tree 12 := .split 21 0xb26332b0609892b690b6b26332b06098b26332b06130b26332b0213090b8b26332b090b676b3b26332b0 0 11 (146889239862455) box11663_2_gram123 box11663_2_gram124
private theorem box11663_2_gram122_checked : box11663_2_gram122.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram121_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram122_run box11663_2_gram122_left_eq box11663_2_gram122_right_eq box11663_2_gram123_checked box11663_2_gram124_checked

private def box11663_2_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram121_right.bind (run row11663Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11663_2_gram125_run0 : Option (Grid 12) := box11663_2_gram125_run0Rows.map Grid.ofRows
private theorem box11663_2_gram125_run0_eq : (box11663_2_gram121_right.bind (run row11663Orientation.signs 1 0x63b7)) = box11663_2_gram125_run0 := by decide +kernel

private theorem box11663_2_gram125_run : box11663_2_gram121_right.bind (run row11663Orientation.signs 1 0x63b7) = box11663_2_gram125_run0 :=
  box11663_2_gram125_run0_eq

def box11663_2_gram125 : Tree 12 := .close 1 0x63b7
private theorem box11663_2_gram125_checked : box11663_2_gram125.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram121_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram125_run (by decide +kernel)

def box11663_2_gram121 : Tree 12 := .split 3 0x96b893b882b6 3 11 (133967693008527) box11663_2_gram122 box11663_2_gram125
private theorem box11663_2_gram121_checked : box11663_2_gram121.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram120_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram121_run box11663_2_gram121_left_eq box11663_2_gram121_right_eq box11663_2_gram122_checked box11663_2_gram125_checked

private def box11663_2_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram120_right.bind (run row11663Orientation.signs 1 0xb986))).map Grid.toRows)
private def box11663_2_gram126_run0 : Option (Grid 12) := box11663_2_gram126_run0Rows.map Grid.ofRows
private theorem box11663_2_gram126_run0_eq : (box11663_2_gram120_right.bind (run row11663Orientation.signs 1 0xb986)) = box11663_2_gram126_run0 := by decide +kernel

private theorem box11663_2_gram126_run : box11663_2_gram120_right.bind (run row11663Orientation.signs 1 0xb986) = box11663_2_gram126_run0 :=
  box11663_2_gram126_run0_eq

def box11663_2_gram126 : Tree 12 := .close 1 0xb986
private theorem box11663_2_gram126_checked : box11663_2_gram126.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram120_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram126_run (by decide +kernel)

def box11663_2_gram120 : Tree 12 := .split 0 0x0 8 11 (-48742144292314) box11663_2_gram121 box11663_2_gram126
private theorem box11663_2_gram120_checked : box11663_2_gram120.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram119_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram120_run box11663_2_gram120_left_eq box11663_2_gram120_right_eq box11663_2_gram121_checked box11663_2_gram126_checked

private theorem box11663_2_gram127_run : box11663_2_gram119_right.bind (run row11663Orientation.signs 0 0x0) = box11663_2_gram119_right :=
  run_from_zero row11663Orientation.signs 0 box11663_2_gram119_right

private def box11663_2_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram119_right 0 0 8 11 (-48742144292314) false).map Grid.toRows)
private def box11663_2_gram127_left : Option (Grid 12) := box11663_2_gram127_leftRows.map Grid.ofRows
private theorem box11663_2_gram127_left_eq : splitChild? row11663Orientation.signs box11663_2_gram119_right 0 0 8 11 (-48742144292314) false = box11663_2_gram127_left := by decide +kernel

private def box11663_2_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram119_right 0 0 8 11 (-48742144292314) true).map Grid.toRows)
private def box11663_2_gram127_right : Option (Grid 12) := box11663_2_gram127_rightRows.map Grid.ofRows
private theorem box11663_2_gram127_right_eq : splitChild? row11663Orientation.signs box11663_2_gram119_right 0 0 8 11 (-48742144292314) true = box11663_2_gram127_right := by decide +kernel

private theorem box11663_2_gram128_run : box11663_2_gram127_left.bind (run row11663Orientation.signs 0 0x0) = box11663_2_gram127_left :=
  run_from_zero row11663Orientation.signs 0 box11663_2_gram127_left

private def box11663_2_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram127_left 0 0 3 11 (133967693008527) false).map Grid.toRows)
private def box11663_2_gram128_left : Option (Grid 12) := box11663_2_gram128_leftRows.map Grid.ofRows
private theorem box11663_2_gram128_left_eq : splitChild? row11663Orientation.signs box11663_2_gram127_left 0 0 3 11 (133967693008527) false = box11663_2_gram128_left := by decide +kernel

private def box11663_2_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram127_left 0 0 3 11 (133967693008527) true).map Grid.toRows)
private def box11663_2_gram128_right : Option (Grid 12) := box11663_2_gram128_rightRows.map Grid.ofRows
private theorem box11663_2_gram128_right_eq : splitChild? row11663Orientation.signs box11663_2_gram127_left 0 0 3 11 (133967693008527) true = box11663_2_gram128_right := by decide +kernel

private def box11663_2_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram128_left.bind (run row11663Orientation.signs 24 0x31828132823121303210218332102183213032102183817272b172b032b0b280213082b672b687b3b26332b0b230b130))).map Grid.toRows)
private def box11663_2_gram129_run0 : Option (Grid 12) := box11663_2_gram129_run0Rows.map Grid.ofRows
private theorem box11663_2_gram129_run0_eq : (box11663_2_gram128_left.bind (run row11663Orientation.signs 24 0x31828132823121303210218332102183213032102183817272b172b032b0b280213082b672b687b3b26332b0b230b130)) = box11663_2_gram129_run0 := by decide +kernel

private theorem box11663_2_gram129_run : box11663_2_gram128_left.bind (run row11663Orientation.signs 24 0x31828132823121303210218332102183213032102183817272b172b032b0b280213082b672b687b3b26332b0b230b130) = box11663_2_gram129_run0 :=
  box11663_2_gram129_run0_eq

def box11663_2_gram129 : Tree 12 := .close 24 0x31828132823121303210218332102183213032102183817272b172b032b0b280213082b672b687b3b26332b0b230b130
private theorem box11663_2_gram129_checked : box11663_2_gram129.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram128_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram129_run (by decide +kernel)

private def box11663_2_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram128_right.bind (run row11663Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11663_2_gram130_run0 : Option (Grid 12) := box11663_2_gram130_run0Rows.map Grid.ofRows
private theorem box11663_2_gram130_run0_eq : (box11663_2_gram128_right.bind (run row11663Orientation.signs 1 0x63b7)) = box11663_2_gram130_run0 := by decide +kernel

private theorem box11663_2_gram130_run : box11663_2_gram128_right.bind (run row11663Orientation.signs 1 0x63b7) = box11663_2_gram130_run0 :=
  box11663_2_gram130_run0_eq

def box11663_2_gram130 : Tree 12 := .close 1 0x63b7
private theorem box11663_2_gram130_checked : box11663_2_gram130.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram128_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram130_run (by decide +kernel)

def box11663_2_gram128 : Tree 12 := .split 0 0x0 3 11 (133967693008527) box11663_2_gram129 box11663_2_gram130
private theorem box11663_2_gram128_checked : box11663_2_gram128.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram127_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram128_run box11663_2_gram128_left_eq box11663_2_gram128_right_eq box11663_2_gram129_checked box11663_2_gram130_checked

private def box11663_2_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram127_right.bind (run row11663Orientation.signs 1 0xb986))).map Grid.toRows)
private def box11663_2_gram131_run0 : Option (Grid 12) := box11663_2_gram131_run0Rows.map Grid.ofRows
private theorem box11663_2_gram131_run0_eq : (box11663_2_gram127_right.bind (run row11663Orientation.signs 1 0xb986)) = box11663_2_gram131_run0 := by decide +kernel

private theorem box11663_2_gram131_run : box11663_2_gram127_right.bind (run row11663Orientation.signs 1 0xb986) = box11663_2_gram131_run0 :=
  box11663_2_gram131_run0_eq

def box11663_2_gram131 : Tree 12 := .close 1 0xb986
private theorem box11663_2_gram131_checked : box11663_2_gram131.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram127_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram131_run (by decide +kernel)

def box11663_2_gram127 : Tree 12 := .split 0 0x0 8 11 (-48742144292314) box11663_2_gram128 box11663_2_gram131
private theorem box11663_2_gram127_checked : box11663_2_gram127.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram119_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram127_run box11663_2_gram127_left_eq box11663_2_gram127_right_eq box11663_2_gram128_checked box11663_2_gram131_checked

def box11663_2_gram119 : Tree 12 := .split 0 0x0 0 11 (166224890194741) box11663_2_gram120 box11663_2_gram127
private theorem box11663_2_gram119_checked : box11663_2_gram119.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram118_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram119_run box11663_2_gram119_left_eq box11663_2_gram119_right_eq box11663_2_gram120_checked box11663_2_gram127_checked

private def box11663_2_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram118_right.bind (run row11663Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11663_2_gram132_run0 : Option (Grid 12) := box11663_2_gram132_run0Rows.map Grid.ofRows
private theorem box11663_2_gram132_run0_eq : (box11663_2_gram118_right.bind (run row11663Orientation.signs 1 0x63b7)) = box11663_2_gram132_run0 := by decide +kernel

private theorem box11663_2_gram132_run : box11663_2_gram118_right.bind (run row11663Orientation.signs 1 0x63b7) = box11663_2_gram132_run0 :=
  box11663_2_gram132_run0_eq

def box11663_2_gram132 : Tree 12 := .close 1 0x63b7
private theorem box11663_2_gram132_checked : box11663_2_gram132.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram118_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram132_run (by decide +kernel)

def box11663_2_gram118 : Tree 12 := .split 0 0x0 3 11 (157610525625455) box11663_2_gram119 box11663_2_gram132
private theorem box11663_2_gram118_checked : box11663_2_gram118.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram106_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram118_run box11663_2_gram118_left_eq box11663_2_gram118_right_eq box11663_2_gram119_checked box11663_2_gram132_checked

def box11663_2_gram106 : Tree 12 := .split 0 0x0 8 11 (-75930341216320) box11663_2_gram107 box11663_2_gram118
private theorem box11663_2_gram106_checked : box11663_2_gram106.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram94_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram106_run box11663_2_gram106_left_eq box11663_2_gram106_right_eq box11663_2_gram107_checked box11663_2_gram118_checked

def box11663_2_gram94 : Tree 12 := .split 3 0xa3b763b7b263 0 11 (127553589530170) box11663_2_gram95 box11663_2_gram106
theorem box11663_2_gram94_checked : box11663_2_gram94.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram32_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram94_run box11663_2_gram94_left_eq box11663_2_gram94_right_eq box11663_2_gram95_checked box11663_2_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
