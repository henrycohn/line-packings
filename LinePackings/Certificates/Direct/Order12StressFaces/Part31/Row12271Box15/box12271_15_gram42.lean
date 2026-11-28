module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box15.Bounds

/-! # Gram checks for row 12271 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12271_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram0_right.bind (run row12271Orientation.signs 1 0x90b8))).map Grid.toRows)
private def box12271_15_gram42_run0 : Option (Grid 12) := box12271_15_gram42_run0Rows.map Grid.ofRows
private theorem box12271_15_gram42_run0_eq : (box12271_15_gram0_right.bind (run row12271Orientation.signs 1 0x90b8)) = box12271_15_gram42_run0 := by decide +kernel

private theorem box12271_15_gram42_run : box12271_15_gram0_right.bind (run row12271Orientation.signs 1 0x90b8) = box12271_15_gram42_run0 :=
  box12271_15_gram42_run0_eq

private def box12271_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram42_run0 0 0 0 11 (115547154681598) false).map Grid.toRows)
private def box12271_15_gram42_left : Option (Grid 12) := box12271_15_gram42_leftRows.map Grid.ofRows
private theorem box12271_15_gram42_left_eq : splitChild? row12271Orientation.signs box12271_15_gram42_run0 0 0 0 11 (115547154681598) false = box12271_15_gram42_left := by decide +kernel

private def box12271_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram42_run0 0 0 0 11 (115547154681598) true).map Grid.toRows)
private def box12271_15_gram42_right : Option (Grid 12) := box12271_15_gram42_rightRows.map Grid.ofRows
private theorem box12271_15_gram42_right_eq : splitChild? row12271Orientation.signs box12271_15_gram42_run0 0 0 0 11 (115547154681598) true = box12271_15_gram42_right := by decide +kernel

private theorem box12271_15_gram43_run : box12271_15_gram42_left.bind (run row12271Orientation.signs 0 0x0) = box12271_15_gram42_left :=
  run_from_zero row12271Orientation.signs 0 box12271_15_gram42_left

private def box12271_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram42_left 0 0 3 11 (-133844419259797) false).map Grid.toRows)
private def box12271_15_gram43_left : Option (Grid 12) := box12271_15_gram43_leftRows.map Grid.ofRows
private theorem box12271_15_gram43_left_eq : splitChild? row12271Orientation.signs box12271_15_gram42_left 0 0 3 11 (-133844419259797) false = box12271_15_gram43_left := by decide +kernel

private def box12271_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram42_left 0 0 3 11 (-133844419259797) true).map Grid.toRows)
private def box12271_15_gram43_right : Option (Grid 12) := box12271_15_gram43_rightRows.map Grid.ofRows
private theorem box12271_15_gram43_right_eq : splitChild? row12271Orientation.signs box12271_15_gram42_left 0 0 3 11 (-133844419259797) true = box12271_15_gram43_right := by decide +kernel

private def box12271_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram43_left.bind (run row12271Orientation.signs 3 0xa083a3b7b083))).map Grid.toRows)
private def box12271_15_gram44_run0 : Option (Grid 12) := box12271_15_gram44_run0Rows.map Grid.ofRows
private theorem box12271_15_gram44_run0_eq : (box12271_15_gram43_left.bind (run row12271Orientation.signs 3 0xa083a3b7b083)) = box12271_15_gram44_run0 := by decide +kernel

private theorem box12271_15_gram44_run : box12271_15_gram43_left.bind (run row12271Orientation.signs 3 0xa083a3b7b083) = box12271_15_gram44_run0 :=
  box12271_15_gram44_run0_eq

private def box12271_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram44_run0 0 0 0 11 (65641202440407) false).map Grid.toRows)
private def box12271_15_gram44_left : Option (Grid 12) := box12271_15_gram44_leftRows.map Grid.ofRows
private theorem box12271_15_gram44_left_eq : splitChild? row12271Orientation.signs box12271_15_gram44_run0 0 0 0 11 (65641202440407) false = box12271_15_gram44_left := by decide +kernel

private def box12271_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram44_run0 0 0 0 11 (65641202440407) true).map Grid.toRows)
private def box12271_15_gram44_right : Option (Grid 12) := box12271_15_gram44_rightRows.map Grid.ofRows
private theorem box12271_15_gram44_right_eq : splitChild? row12271Orientation.signs box12271_15_gram44_run0 0 0 0 11 (65641202440407) true = box12271_15_gram44_right := by decide +kernel

private theorem box12271_15_gram45_run : box12271_15_gram44_left.bind (run row12271Orientation.signs 0 0x0) = box12271_15_gram44_left :=
  run_from_zero row12271Orientation.signs 0 box12271_15_gram44_left

private def box12271_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram44_left 0 0 3 11 (-171771638454618) false).map Grid.toRows)
private def box12271_15_gram45_left : Option (Grid 12) := box12271_15_gram45_leftRows.map Grid.ofRows
private theorem box12271_15_gram45_left_eq : splitChild? row12271Orientation.signs box12271_15_gram44_left 0 0 3 11 (-171771638454618) false = box12271_15_gram45_left := by decide +kernel

private def box12271_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram44_left 0 0 3 11 (-171771638454618) true).map Grid.toRows)
private def box12271_15_gram45_right : Option (Grid 12) := box12271_15_gram45_rightRows.map Grid.ofRows
private theorem box12271_15_gram45_right_eq : splitChild? row12271Orientation.signs box12271_15_gram44_left 0 0 3 11 (-171771638454618) true = box12271_15_gram45_right := by decide +kernel

private def box12271_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram45_left.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_15_gram46_run0 : Option (Grid 12) := box12271_15_gram46_run0Rows.map Grid.ofRows
private theorem box12271_15_gram46_run0_eq : (box12271_15_gram45_left.bind (run row12271Orientation.signs 1 0xb130)) = box12271_15_gram46_run0 := by decide +kernel

private theorem box12271_15_gram46_run : box12271_15_gram45_left.bind (run row12271Orientation.signs 1 0xb130) = box12271_15_gram46_run0 :=
  box12271_15_gram46_run0_eq

def box12271_15_gram46 : Tree 12 := .close 1 0xb130
private theorem box12271_15_gram46_checked : box12271_15_gram46.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram45_left = true :=
  Tree.checkToFrom_close_eq box12271_15_gram46_run (by decide +kernel)

private def box12271_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram45_right.bind (run row12271Orientation.signs 3 0x875353b8a3b7))).map Grid.toRows)
private def box12271_15_gram47_run0 : Option (Grid 12) := box12271_15_gram47_run0Rows.map Grid.ofRows
private theorem box12271_15_gram47_run0_eq : (box12271_15_gram45_right.bind (run row12271Orientation.signs 3 0x875353b8a3b7)) = box12271_15_gram47_run0 := by decide +kernel

private theorem box12271_15_gram47_run : box12271_15_gram45_right.bind (run row12271Orientation.signs 3 0x875353b8a3b7) = box12271_15_gram47_run0 :=
  box12271_15_gram47_run0_eq

private def box12271_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram47_run0 0 0 0 11 (43518327077082) false).map Grid.toRows)
private def box12271_15_gram47_left : Option (Grid 12) := box12271_15_gram47_leftRows.map Grid.ofRows
private theorem box12271_15_gram47_left_eq : splitChild? row12271Orientation.signs box12271_15_gram47_run0 0 0 0 11 (43518327077082) false = box12271_15_gram47_left := by decide +kernel

private def box12271_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram47_run0 0 0 0 11 (43518327077082) true).map Grid.toRows)
private def box12271_15_gram47_right : Option (Grid 12) := box12271_15_gram47_rightRows.map Grid.ofRows
private theorem box12271_15_gram47_right_eq : splitChild? row12271Orientation.signs box12271_15_gram47_run0 0 0 0 11 (43518327077082) true = box12271_15_gram47_right := by decide +kernel

private def box12271_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram47_left.bind (run row12271Orientation.signs 2 0x50b850b2))).map Grid.toRows)
private def box12271_15_gram48_run0 : Option (Grid 12) := box12271_15_gram48_run0Rows.map Grid.ofRows
private theorem box12271_15_gram48_run0_eq : (box12271_15_gram47_left.bind (run row12271Orientation.signs 2 0x50b850b2)) = box12271_15_gram48_run0 := by decide +kernel

private theorem box12271_15_gram48_run : box12271_15_gram47_left.bind (run row12271Orientation.signs 2 0x50b850b2) = box12271_15_gram48_run0 :=
  box12271_15_gram48_run0_eq

private def box12271_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram48_run0 0 0 3 11 (-152808028857208) false).map Grid.toRows)
private def box12271_15_gram48_left : Option (Grid 12) := box12271_15_gram48_leftRows.map Grid.ofRows
private theorem box12271_15_gram48_left_eq : splitChild? row12271Orientation.signs box12271_15_gram48_run0 0 0 3 11 (-152808028857208) false = box12271_15_gram48_left := by decide +kernel

private def box12271_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram48_run0 0 0 3 11 (-152808028857208) true).map Grid.toRows)
private def box12271_15_gram48_right : Option (Grid 12) := box12271_15_gram48_rightRows.map Grid.ofRows
private theorem box12271_15_gram48_right_eq : splitChild? row12271Orientation.signs box12271_15_gram48_run0 0 0 3 11 (-152808028857208) true = box12271_15_gram48_right := by decide +kernel

private def box12271_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram48_left.bind (run row12271Orientation.signs 22 0xb1a4a18381b0b1a4a18381b0b18381705120a8b7a5b3a0b3a08370838073875353b8a8b7a3b787b370b3b130))).map Grid.toRows)
private def box12271_15_gram49_run0 : Option (Grid 12) := box12271_15_gram49_run0Rows.map Grid.ofRows
private theorem box12271_15_gram49_run0_eq : (box12271_15_gram48_left.bind (run row12271Orientation.signs 22 0xb1a4a18381b0b1a4a18381b0b18381705120a8b7a5b3a0b3a08370838073875353b8a8b7a3b787b370b3b130)) = box12271_15_gram49_run0 := by decide +kernel

private theorem box12271_15_gram49_run : box12271_15_gram48_left.bind (run row12271Orientation.signs 22 0xb1a4a18381b0b1a4a18381b0b18381705120a8b7a5b3a0b3a08370838073875353b8a8b7a3b787b370b3b130) = box12271_15_gram49_run0 :=
  box12271_15_gram49_run0_eq

private def box12271_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram49_run0 0 0 0 11 (32456889395420) false).map Grid.toRows)
private def box12271_15_gram49_left : Option (Grid 12) := box12271_15_gram49_leftRows.map Grid.ofRows
private theorem box12271_15_gram49_left_eq : splitChild? row12271Orientation.signs box12271_15_gram49_run0 0 0 0 11 (32456889395420) false = box12271_15_gram49_left := by decide +kernel

private def box12271_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram49_run0 0 0 0 11 (32456889395420) true).map Grid.toRows)
private def box12271_15_gram49_right : Option (Grid 12) := box12271_15_gram49_rightRows.map Grid.ofRows
private theorem box12271_15_gram49_right_eq : splitChild? row12271Orientation.signs box12271_15_gram49_run0 0 0 0 11 (32456889395420) true = box12271_15_gram49_right := by decide +kernel

private def box12271_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram49_left.bind (run row12271Orientation.signs 29 0xa19491b2a9b090b290b192b6b28582a3a25391b290b292b1a251a2b021b0321082b5b25151b021b0b250512050b8b1a491a4a18350b281b0b130))).map Grid.toRows)
private def box12271_15_gram50_run0 : Option (Grid 12) := box12271_15_gram50_run0Rows.map Grid.ofRows
private theorem box12271_15_gram50_run0_eq : (box12271_15_gram49_left.bind (run row12271Orientation.signs 29 0xa19491b2a9b090b290b192b6b28582a3a25391b290b292b1a251a2b021b0321082b5b25151b021b0b250512050b8b1a491a4a18350b281b0b130)) = box12271_15_gram50_run0 := by decide +kernel

private theorem box12271_15_gram50_run : box12271_15_gram49_left.bind (run row12271Orientation.signs 29 0xa19491b2a9b090b290b192b6b28582a3a25391b290b292b1a251a2b021b0321082b5b25151b021b0b250512050b8b1a491a4a18350b281b0b130) = box12271_15_gram50_run0 :=
  box12271_15_gram50_run0_eq

def box12271_15_gram50 : Tree 12 := .close 29 0xa19491b2a9b090b290b192b6b28582a3a25391b290b292b1a251a2b021b0321082b5b25151b021b0b250512050b8b1a491a4a18350b281b0b130
private theorem box12271_15_gram50_checked : box12271_15_gram50.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram49_left = true :=
  Tree.checkToFrom_close_eq box12271_15_gram50_run (by decide +kernel)

private def box12271_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram49_right.bind (run row12271Orientation.signs 32 0xb92192b091b02130b120b210321032b892b690b682b5b28591a482a3a183815360b2513290b132b021b0b120b210a210321082b5b285a1b482a3a25391b290b292b1b4a1b251a251a2b032b021b0b210a210321082b5a1b4b1a491a4a0b3a183b25181b051b021b0b130))).map Grid.toRows)
private def box12271_15_gram51_run0 : Option (Grid 12) := box12271_15_gram51_run0Rows.map Grid.ofRows
private theorem box12271_15_gram51_run0_eq : (box12271_15_gram49_right.bind (run row12271Orientation.signs 32 0xb92192b091b02130b120b210321032b892b690b682b5b28591a482a3a183815360b2513290b132b021b0b120b210a210321082b5b285a1b482a3a25391b290b292b1b4a1b251a251a2b032b021b0b210a210321082b5a1b4b1a491a4a0b3a183b25181b051b021b0b130)) = box12271_15_gram51_run0 := by decide +kernel

private def box12271_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram51_run0.bind (run row12271Orientation.signs 21 0xb92192b091b02130b120b210321032b892b690b682b5b28591a482a3a183815360b2513290b132b021b0))).map Grid.toRows)
private def box12271_15_gram51_run32 : Option (Grid 12) := box12271_15_gram51_run32Rows.map Grid.ofRows
private theorem box12271_15_gram51_run32_eq : (box12271_15_gram51_run0.bind (run row12271Orientation.signs 21 0xb92192b091b02130b120b210321032b892b690b682b5b28591a482a3a183815360b2513290b132b021b0)) = box12271_15_gram51_run32 := by decide +kernel

private theorem box12271_15_gram51_run : box12271_15_gram49_right.bind (run row12271Orientation.signs 53 0xb92192b091b02130b120b210321032b892b690b682b5b28591a482a3a183815360b2513290b132b021b0b120b210a210321082b5b285a1b482a3a25391b290b292b1b4a1b251a251a2b032b021b0b210a210321082b5a1b4b1a491a4a0b3a183b25181b051b021b0b130) = box12271_15_gram51_run32 :=
  run_from_eq row12271Orientation.signs 32 21 0xb92192b091b02130b120b210321032b892b690b682b5b28591a482a3a183815360b2513290b132b021b0b120b210a210321082b5b285a1b482a3a25391b290b292b1b4a1b251a251a2b032b021b0b210a210321082b5a1b4b1a491a4a0b3a183b25181b051b021b0b130 box12271_15_gram51_run0_eq (box12271_15_gram51_run32_eq)

def box12271_15_gram51 : Tree 12 := .close 53 0xb92192b091b02130b120b210321032b892b690b682b5b28591a482a3a183815360b2513290b132b021b0b120b210a210321082b5b285a1b482a3a25391b290b292b1b4a1b251a251a2b032b021b0b210a210321082b5a1b4b1a491a4a0b3a183b25181b051b021b0b130
private theorem box12271_15_gram51_checked : box12271_15_gram51.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box12271_15_gram51_run (by decide +kernel)

def box12271_15_gram49 : Tree 12 := .split 22 0xb1a4a18381b0b1a4a18381b0b18381705120a8b7a5b3a0b3a08370838073875353b8a8b7a3b787b370b3b130 0 11 (32456889395420) box12271_15_gram50 box12271_15_gram51
private theorem box12271_15_gram49_checked : box12271_15_gram49.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box12271_15_gram49_run box12271_15_gram49_left_eq box12271_15_gram49_right_eq box12271_15_gram50_checked box12271_15_gram51_checked

private def box12271_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram48_right.bind (run row12271Orientation.signs 16 0x613090b66052a8b7a9b3a5b365b3b183817393b863b853b8a3b793b763b787b3))).map Grid.toRows)
private def box12271_15_gram52_run0 : Option (Grid 12) := box12271_15_gram52_run0Rows.map Grid.ofRows
private theorem box12271_15_gram52_run0_eq : (box12271_15_gram48_right.bind (run row12271Orientation.signs 16 0x613090b66052a8b7a9b3a5b365b3b183817393b863b853b8a3b793b763b787b3)) = box12271_15_gram52_run0 := by decide +kernel

private theorem box12271_15_gram52_run : box12271_15_gram48_right.bind (run row12271Orientation.signs 16 0x613090b66052a8b7a9b3a5b365b3b183817393b863b853b8a3b793b763b787b3) = box12271_15_gram52_run0 :=
  box12271_15_gram52_run0_eq

private def box12271_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram52_run0 0 0 0 11 (32456889395420) false).map Grid.toRows)
private def box12271_15_gram52_left : Option (Grid 12) := box12271_15_gram52_leftRows.map Grid.ofRows
private theorem box12271_15_gram52_left_eq : splitChild? row12271Orientation.signs box12271_15_gram52_run0 0 0 0 11 (32456889395420) false = box12271_15_gram52_left := by decide +kernel

private def box12271_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram52_run0 0 0 0 11 (32456889395420) true).map Grid.toRows)
private def box12271_15_gram52_right : Option (Grid 12) := box12271_15_gram52_rightRows.map Grid.ofRows
private theorem box12271_15_gram52_right_eq : splitChild? row12271Orientation.signs box12271_15_gram52_run0 0 0 0 11 (32456889395420) true = box12271_15_gram52_right := by decide +kernel

private def box12271_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram52_left.bind (run row12271Orientation.signs 14 0xb052b26121b0b25061b961b791a450b3a18350b291b081b061b0b130))).map Grid.toRows)
private def box12271_15_gram53_run0 : Option (Grid 12) := box12271_15_gram53_run0Rows.map Grid.ofRows
private theorem box12271_15_gram53_run0_eq : (box12271_15_gram52_left.bind (run row12271Orientation.signs 14 0xb052b26121b0b25061b961b791a450b3a18350b291b081b061b0b130)) = box12271_15_gram53_run0 := by decide +kernel

private theorem box12271_15_gram53_run : box12271_15_gram52_left.bind (run row12271Orientation.signs 14 0xb052b26121b0b25061b961b791a450b3a18350b291b081b061b0b130) = box12271_15_gram53_run0 :=
  box12271_15_gram53_run0_eq

def box12271_15_gram53 : Tree 12 := .close 14 0xb052b26121b0b25061b961b791a450b3a18350b291b081b061b0b130
private theorem box12271_15_gram53_checked : box12271_15_gram53.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box12271_15_gram53_run (by decide +kernel)

private def box12271_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram52_right.bind (run row12271Orientation.signs 23 0x90b191b091a4a153903191b051b091a4a15350b2903151b0b25090b691a4a15350b2605251b0b250512050b8b130))).map Grid.toRows)
private def box12271_15_gram54_run0 : Option (Grid 12) := box12271_15_gram54_run0Rows.map Grid.ofRows
private theorem box12271_15_gram54_run0_eq : (box12271_15_gram52_right.bind (run row12271Orientation.signs 23 0x90b191b091a4a153903191b051b091a4a15350b2903151b0b25090b691a4a15350b2605251b0b250512050b8b130)) = box12271_15_gram54_run0 := by decide +kernel

private theorem box12271_15_gram54_run : box12271_15_gram52_right.bind (run row12271Orientation.signs 23 0x90b191b091a4a153903191b051b091a4a15350b2903151b0b25090b691a4a15350b2605251b0b250512050b8b130) = box12271_15_gram54_run0 :=
  box12271_15_gram54_run0_eq

private def box12271_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram54_run0 0 0 3 11 (-143326224058503) false).map Grid.toRows)
private def box12271_15_gram54_left : Option (Grid 12) := box12271_15_gram54_leftRows.map Grid.ofRows
private theorem box12271_15_gram54_left_eq : splitChild? row12271Orientation.signs box12271_15_gram54_run0 0 0 3 11 (-143326224058503) false = box12271_15_gram54_left := by decide +kernel

private def box12271_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram54_run0 0 0 3 11 (-143326224058503) true).map Grid.toRows)
private def box12271_15_gram54_right : Option (Grid 12) := box12271_15_gram54_rightRows.map Grid.ofRows
private theorem box12271_15_gram54_right_eq : splitChild? row12271Orientation.signs box12271_15_gram54_run0 0 0 3 11 (-143326224058503) true = box12271_15_gram54_right := by decide +kernel

private def box12271_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram54_left.bind (run row12271Orientation.signs 21 0x10b990b6b196b1a491a4a983a183605290b191b081b061b0a8b7a3b791a487b365b3b153a15351b0b130))).map Grid.toRows)
private def box12271_15_gram55_run0 : Option (Grid 12) := box12271_15_gram55_run0Rows.map Grid.ofRows
private theorem box12271_15_gram55_run0_eq : (box12271_15_gram54_left.bind (run row12271Orientation.signs 21 0x10b990b6b196b1a491a4a983a183605290b191b081b061b0a8b7a3b791a487b365b3b153a15351b0b130)) = box12271_15_gram55_run0 := by decide +kernel

private theorem box12271_15_gram55_run : box12271_15_gram54_left.bind (run row12271Orientation.signs 21 0x10b990b6b196b1a491a4a983a183605290b191b081b061b0a8b7a3b791a487b365b3b153a15351b0b130) = box12271_15_gram55_run0 :=
  box12271_15_gram55_run0_eq

def box12271_15_gram55 : Tree 12 := .close 21 0x10b990b6b196b1a491a4a983a183605290b191b081b061b0a8b7a3b791a487b365b3b153a15351b0b130
private theorem box12271_15_gram55_checked : box12271_15_gram55.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram54_left = true :=
  Tree.checkToFrom_close_eq box12271_15_gram55_run (by decide +kernel)

private def box12271_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram54_right.bind (run row12271Orientation.signs 7 0xb1a7a194a9b3715391b051b0b130))).map Grid.toRows)
private def box12271_15_gram56_run0 : Option (Grid 12) := box12271_15_gram56_run0Rows.map Grid.ofRows
private theorem box12271_15_gram56_run0_eq : (box12271_15_gram54_right.bind (run row12271Orientation.signs 7 0xb1a7a194a9b3715391b051b0b130)) = box12271_15_gram56_run0 := by decide +kernel

private theorem box12271_15_gram56_run : box12271_15_gram54_right.bind (run row12271Orientation.signs 7 0xb1a7a194a9b3715391b051b0b130) = box12271_15_gram56_run0 :=
  box12271_15_gram56_run0_eq

def box12271_15_gram56 : Tree 12 := .close 7 0xb1a7a194a9b3715391b051b0b130
private theorem box12271_15_gram56_checked : box12271_15_gram56.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram54_right = true :=
  Tree.checkToFrom_close_eq box12271_15_gram56_run (by decide +kernel)

def box12271_15_gram54 : Tree 12 := .split 23 0x90b191b091a4a153903191b051b091a4a15350b2903151b0b25090b691a4a15350b2605251b0b250512050b8b130 3 11 (-143326224058503) box12271_15_gram55 box12271_15_gram56
private theorem box12271_15_gram54_checked : box12271_15_gram54.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram52_right = true :=
  Tree.checkToFrom_split_eq box12271_15_gram54_run box12271_15_gram54_left_eq box12271_15_gram54_right_eq box12271_15_gram55_checked box12271_15_gram56_checked

def box12271_15_gram52 : Tree 12 := .split 16 0x613090b66052a8b7a9b3a5b365b3b183817393b863b853b8a3b793b763b787b3 0 11 (32456889395420) box12271_15_gram53 box12271_15_gram54
private theorem box12271_15_gram52_checked : box12271_15_gram52.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram48_right = true :=
  Tree.checkToFrom_split_eq box12271_15_gram52_run box12271_15_gram52_left_eq box12271_15_gram52_right_eq box12271_15_gram53_checked box12271_15_gram54_checked

def box12271_15_gram48 : Tree 12 := .split 2 0x50b850b2 3 11 (-152808028857208) box12271_15_gram49 box12271_15_gram52
private theorem box12271_15_gram48_checked : box12271_15_gram48.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram47_left = true :=
  Tree.checkToFrom_split_eq box12271_15_gram48_run box12271_15_gram48_left_eq box12271_15_gram48_right_eq box12271_15_gram49_checked box12271_15_gram52_checked

private def box12271_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram47_right.bind (run row12271Orientation.signs 4 0x321021b0b130b120))).map Grid.toRows)
private def box12271_15_gram57_run0 : Option (Grid 12) := box12271_15_gram57_run0Rows.map Grid.ofRows
private theorem box12271_15_gram57_run0_eq : (box12271_15_gram47_right.bind (run row12271Orientation.signs 4 0x321021b0b130b120)) = box12271_15_gram57_run0 := by decide +kernel

private theorem box12271_15_gram57_run : box12271_15_gram47_right.bind (run row12271Orientation.signs 4 0x321021b0b130b120) = box12271_15_gram57_run0 :=
  box12271_15_gram57_run0_eq

private def box12271_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram57_run0 0 0 3 11 (-152808028857208) false).map Grid.toRows)
private def box12271_15_gram57_left : Option (Grid 12) := box12271_15_gram57_leftRows.map Grid.ofRows
private theorem box12271_15_gram57_left_eq : splitChild? row12271Orientation.signs box12271_15_gram57_run0 0 0 3 11 (-152808028857208) false = box12271_15_gram57_left := by decide +kernel

private def box12271_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram57_run0 0 0 3 11 (-152808028857208) true).map Grid.toRows)
private def box12271_15_gram57_right : Option (Grid 12) := box12271_15_gram57_rightRows.map Grid.ofRows
private theorem box12271_15_gram57_right_eq : splitChild? row12271Orientation.signs box12271_15_gram57_run0 0 0 3 11 (-152808028857208) true = box12271_15_gram57_right := by decide +kernel

private def box12271_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram57_left.bind (run row12271Orientation.signs 29 0xb28582a3a25332b0b280a280a8b782b5b285a5b3a0b3a08380738753a2b0b210a210321053b8a8b7a3b782b5a1b487b3a0b370b321b0b230b130))).map Grid.toRows)
private def box12271_15_gram58_run0 : Option (Grid 12) := box12271_15_gram58_run0Rows.map Grid.ofRows
private theorem box12271_15_gram58_run0_eq : (box12271_15_gram57_left.bind (run row12271Orientation.signs 29 0xb28582a3a25332b0b280a280a8b782b5b285a5b3a0b3a08380738753a2b0b210a210321053b8a8b7a3b782b5a1b487b3a0b370b321b0b230b130)) = box12271_15_gram58_run0 := by decide +kernel

private theorem box12271_15_gram58_run : box12271_15_gram57_left.bind (run row12271Orientation.signs 29 0xb28582a3a25332b0b280a280a8b782b5b285a5b3a0b3a08380738753a2b0b210a210321053b8a8b7a3b782b5a1b487b3a0b370b321b0b230b130) = box12271_15_gram58_run0 :=
  box12271_15_gram58_run0_eq

def box12271_15_gram58 : Tree 12 := .close 29 0xb28582a3a25332b0b280a280a8b782b5b285a5b3a0b3a08380738753a2b0b210a210321053b8a8b7a3b782b5a1b487b3a0b370b321b0b230b130
private theorem box12271_15_gram58_checked : box12271_15_gram58.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box12271_15_gram58_run (by decide +kernel)

private def box12271_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram57_right.bind (run row12271Orientation.signs 32 0x10535162506265b161b051b021b061b960b9b1935193506290b1b980613060b991a4a9b3b19390b193b891a4a9b3b19393b091b0b980b19390b1903191a4b193a18360528170512090b850b8a8b791a4a9b365b3a183708380738753817093b863b853b8a8b7a3b793b763b787b370b3))).map Grid.toRows)
private def box12271_15_gram59_run0 : Option (Grid 12) := box12271_15_gram59_run0Rows.map Grid.ofRows
private theorem box12271_15_gram59_run0_eq : (box12271_15_gram57_right.bind (run row12271Orientation.signs 32 0x10535162506265b161b051b021b061b960b9b1935193506290b1b980613060b991a4a9b3b19390b193b891a4a9b3b19393b091b0b980b19390b1903191a4b193a18360528170512090b850b8a8b791a4a9b365b3a183708380738753817093b863b853b8a8b7a3b793b763b787b370b3)) = box12271_15_gram59_run0 := by decide +kernel

private def box12271_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram59_run0.bind (run row12271Orientation.signs 24 0x10535162506265b161b051b021b061b960b9b1935193506290b1b980613060b991a4a9b3b19390b193b891a4a9b3b193))).map Grid.toRows)
private def box12271_15_gram59_run32 : Option (Grid 12) := box12271_15_gram59_run32Rows.map Grid.ofRows
private theorem box12271_15_gram59_run32_eq : (box12271_15_gram59_run0.bind (run row12271Orientation.signs 24 0x10535162506265b161b051b021b061b960b9b1935193506290b1b980613060b991a4a9b3b19390b193b891a4a9b3b193)) = box12271_15_gram59_run32 := by decide +kernel

private theorem box12271_15_gram59_run : box12271_15_gram57_right.bind (run row12271Orientation.signs 56 0x10535162506265b161b051b021b061b960b9b1935193506290b1b980613060b991a4a9b3b19390b193b891a4a9b3b19393b091b0b980b19390b1903191a4b193a18360528170512090b850b8a8b791a4a9b365b3a183708380738753817093b863b853b8a8b7a3b793b763b787b370b3) = box12271_15_gram59_run32 :=
  run_from_eq row12271Orientation.signs 32 24 0x10535162506265b161b051b021b061b960b9b1935193506290b1b980613060b991a4a9b3b19390b193b891a4a9b3b19393b091b0b980b19390b1903191a4b193a18360528170512090b850b8a8b791a4a9b365b3a183708380738753817093b863b853b8a8b7a3b793b763b787b370b3 box12271_15_gram59_run0_eq (box12271_15_gram59_run32_eq)

def box12271_15_gram59 : Tree 12 := .close 56 0x10535162506265b161b051b021b061b960b9b1935193506290b1b980613060b991a4a9b3b19390b193b891a4a9b3b19393b091b0b980b19390b1903191a4b193a18360528170512090b850b8a8b791a4a9b365b3a183708380738753817093b863b853b8a8b7a3b793b763b787b370b3
private theorem box12271_15_gram59_checked : box12271_15_gram59.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box12271_15_gram59_run (by decide +kernel)

def box12271_15_gram57 : Tree 12 := .split 4 0x321021b0b130b120 3 11 (-152808028857208) box12271_15_gram58 box12271_15_gram59
private theorem box12271_15_gram57_checked : box12271_15_gram57.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box12271_15_gram57_run box12271_15_gram57_left_eq box12271_15_gram57_right_eq box12271_15_gram58_checked box12271_15_gram59_checked

def box12271_15_gram47 : Tree 12 := .split 3 0x875353b8a3b7 0 11 (43518327077082) box12271_15_gram48 box12271_15_gram57
private theorem box12271_15_gram47_checked : box12271_15_gram47.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram45_right = true :=
  Tree.checkToFrom_split_eq box12271_15_gram47_run box12271_15_gram47_left_eq box12271_15_gram47_right_eq box12271_15_gram48_checked box12271_15_gram57_checked

def box12271_15_gram45 : Tree 12 := .split 0 0x0 3 11 (-171771638454618) box12271_15_gram46 box12271_15_gram47
private theorem box12271_15_gram45_checked : box12271_15_gram45.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram44_left = true :=
  Tree.checkToFrom_split_eq box12271_15_gram45_run box12271_15_gram45_left_eq box12271_15_gram45_right_eq box12271_15_gram46_checked box12271_15_gram47_checked

private def box12271_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram44_right.bind (run row12271Orientation.signs 32 0xb28582a3a2b1b25151b0a280b2302130b1205120a210321032b882b5b285a1b4a0b350b3a183b4a1a2b081702130b120321053b832b8a3b782b5b285a1b487b3b310b21050b8a1b782b5a0b370b321b0b380b230b130b120))).map Grid.toRows)
private def box12271_15_gram60_run0 : Option (Grid 12) := box12271_15_gram60_run0Rows.map Grid.ofRows
private theorem box12271_15_gram60_run0_eq : (box12271_15_gram44_right.bind (run row12271Orientation.signs 32 0xb28582a3a2b1b25151b0a280b2302130b1205120a210321032b882b5b285a1b4a0b350b3a183b4a1a2b081702130b120321053b832b8a3b782b5b285a1b487b3b310b21050b8a1b782b5a0b370b321b0b380b230b130b120)) = box12271_15_gram60_run0 := by decide +kernel

private def box12271_15_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram60_run0.bind (run row12271Orientation.signs 12 0xb28582a3a2b1b25151b0a280b2302130b1205120a2103210))).map Grid.toRows)
private def box12271_15_gram60_run32 : Option (Grid 12) := box12271_15_gram60_run32Rows.map Grid.ofRows
private theorem box12271_15_gram60_run32_eq : (box12271_15_gram60_run0.bind (run row12271Orientation.signs 12 0xb28582a3a2b1b25151b0a280b2302130b1205120a2103210)) = box12271_15_gram60_run32 := by decide +kernel

private theorem box12271_15_gram60_run : box12271_15_gram44_right.bind (run row12271Orientation.signs 44 0xb28582a3a2b1b25151b0a280b2302130b1205120a210321032b882b5b285a1b4a0b350b3a183b4a1a2b081702130b120321053b832b8a3b782b5b285a1b487b3b310b21050b8a1b782b5a0b370b321b0b380b230b130b120) = box12271_15_gram60_run32 :=
  run_from_eq row12271Orientation.signs 32 12 0xb28582a3a2b1b25151b0a280b2302130b1205120a210321032b882b5b285a1b4a0b350b3a183b4a1a2b081702130b120321053b832b8a3b782b5b285a1b487b3b310b21050b8a1b782b5a0b370b321b0b380b230b130b120 box12271_15_gram60_run0_eq (box12271_15_gram60_run32_eq)

def box12271_15_gram60 : Tree 12 := .close 44 0xb28582a3a2b1b25151b0a280b2302130b1205120a210321032b882b5b285a1b4a0b350b3a183b4a1a2b081702130b120321053b832b8a3b782b5b285a1b487b3b310b21050b8a1b782b5a0b370b321b0b380b230b130b120
private theorem box12271_15_gram60_checked : box12271_15_gram60.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box12271_15_gram60_run (by decide +kernel)

def box12271_15_gram44 : Tree 12 := .split 3 0xa083a3b7b083 0 11 (65641202440407) box12271_15_gram45 box12271_15_gram60
private theorem box12271_15_gram44_checked : box12271_15_gram44.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram43_left = true :=
  Tree.checkToFrom_split_eq box12271_15_gram44_run box12271_15_gram44_left_eq box12271_15_gram44_right_eq box12271_15_gram45_checked box12271_15_gram60_checked

private def box12271_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram43_right.bind (run row12271Orientation.signs 5 0xb38693b863b893b763b7))).map Grid.toRows)
private def box12271_15_gram61_run0 : Option (Grid 12) := box12271_15_gram61_run0Rows.map Grid.ofRows
private theorem box12271_15_gram61_run0_eq : (box12271_15_gram43_right.bind (run row12271Orientation.signs 5 0xb38693b863b893b763b7)) = box12271_15_gram61_run0 := by decide +kernel

private theorem box12271_15_gram61_run : box12271_15_gram43_right.bind (run row12271Orientation.signs 5 0xb38693b863b893b763b7) = box12271_15_gram61_run0 :=
  box12271_15_gram61_run0_eq

private def box12271_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram61_run0 0 0 0 11 (68471303197678) false).map Grid.toRows)
private def box12271_15_gram61_left : Option (Grid 12) := box12271_15_gram61_leftRows.map Grid.ofRows
private theorem box12271_15_gram61_left_eq : splitChild? row12271Orientation.signs box12271_15_gram61_run0 0 0 0 11 (68471303197678) false = box12271_15_gram61_left := by decide +kernel

private def box12271_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram61_run0 0 0 0 11 (68471303197678) true).map Grid.toRows)
private def box12271_15_gram61_right : Option (Grid 12) := box12271_15_gram61_rightRows.map Grid.ofRows
private theorem box12271_15_gram61_right_eq : splitChild? row12271Orientation.signs box12271_15_gram61_run0 0 0 0 11 (68471303197678) true = box12271_15_gram61_right := by decide +kernel

private theorem box12271_15_gram62_run : box12271_15_gram61_left.bind (run row12271Orientation.signs 0 0x0) = box12271_15_gram61_left :=
  run_from_zero row12271Orientation.signs 0 box12271_15_gram61_left

private def box12271_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram61_left 0 0 3 11 (-101566476930783) false).map Grid.toRows)
private def box12271_15_gram62_left : Option (Grid 12) := box12271_15_gram62_leftRows.map Grid.ofRows
private theorem box12271_15_gram62_left_eq : splitChild? row12271Orientation.signs box12271_15_gram61_left 0 0 3 11 (-101566476930783) false = box12271_15_gram62_left := by decide +kernel

private def box12271_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram61_left 0 0 3 11 (-101566476930783) true).map Grid.toRows)
private def box12271_15_gram62_right : Option (Grid 12) := box12271_15_gram62_rightRows.map Grid.ofRows
private theorem box12271_15_gram62_right_eq : splitChild? row12271Orientation.signs box12271_15_gram61_left 0 0 3 11 (-101566476930783) true = box12271_15_gram62_right := by decide +kernel

private def box12271_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram62_left.bind (run row12271Orientation.signs 5 0x65a7a5b353b8a3b7a6b3))).map Grid.toRows)
private def box12271_15_gram63_run0 : Option (Grid 12) := box12271_15_gram63_run0Rows.map Grid.ofRows
private theorem box12271_15_gram63_run0_eq : (box12271_15_gram62_left.bind (run row12271Orientation.signs 5 0x65a7a5b353b8a3b7a6b3)) = box12271_15_gram63_run0 := by decide +kernel

private theorem box12271_15_gram63_run : box12271_15_gram62_left.bind (run row12271Orientation.signs 5 0x65a7a5b353b8a3b7a6b3) = box12271_15_gram63_run0 :=
  box12271_15_gram63_run0_eq

private def box12271_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram63_run0 0 0 0 11 (44933377455718) false).map Grid.toRows)
private def box12271_15_gram63_left : Option (Grid 12) := box12271_15_gram63_leftRows.map Grid.ofRows
private theorem box12271_15_gram63_left_eq : splitChild? row12271Orientation.signs box12271_15_gram63_run0 0 0 0 11 (44933377455718) false = box12271_15_gram63_left := by decide +kernel

private def box12271_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram63_run0 0 0 0 11 (44933377455718) true).map Grid.toRows)
private def box12271_15_gram63_right : Option (Grid 12) := box12271_15_gram63_rightRows.map Grid.ofRows
private theorem box12271_15_gram63_right_eq : splitChild? row12271Orientation.signs box12271_15_gram63_run0 0 0 0 11 (44933377455718) true = box12271_15_gram63_right := by decide +kernel

private def box12271_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram63_left.bind (run row12271Orientation.signs 2 0x605250b8))).map Grid.toRows)
private def box12271_15_gram64_run0 : Option (Grid 12) := box12271_15_gram64_run0Rows.map Grid.ofRows
private theorem box12271_15_gram64_run0_eq : (box12271_15_gram63_left.bind (run row12271Orientation.signs 2 0x605250b8)) = box12271_15_gram64_run0 := by decide +kernel

private theorem box12271_15_gram64_run : box12271_15_gram63_left.bind (run row12271Orientation.signs 2 0x605250b8) = box12271_15_gram64_run0 :=
  box12271_15_gram64_run0_eq

private def box12271_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram64_run0 0 0 3 11 (-117705448095290) false).map Grid.toRows)
private def box12271_15_gram64_left : Option (Grid 12) := box12271_15_gram64_leftRows.map Grid.ofRows
private theorem box12271_15_gram64_left_eq : splitChild? row12271Orientation.signs box12271_15_gram64_run0 0 0 3 11 (-117705448095290) false = box12271_15_gram64_left := by decide +kernel

private def box12271_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram64_run0 0 0 3 11 (-117705448095290) true).map Grid.toRows)
private def box12271_15_gram64_right : Option (Grid 12) := box12271_15_gram64_rightRows.map Grid.ofRows
private theorem box12271_15_gram64_right_eq : splitChild? row12271Orientation.signs box12271_15_gram64_run0 0 0 3 11 (-117705448095290) true = box12271_15_gram64_right := by decide +kernel

private def box12271_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram64_left.bind (run row12271Orientation.signs 13 0xb630632060b770b360b3605270b850b865a787b3a5b375b380b3))).map Grid.toRows)
private def box12271_15_gram65_run0 : Option (Grid 12) := box12271_15_gram65_run0Rows.map Grid.ofRows
private theorem box12271_15_gram65_run0_eq : (box12271_15_gram64_left.bind (run row12271Orientation.signs 13 0xb630632060b770b360b3605270b850b865a787b3a5b375b380b3)) = box12271_15_gram65_run0 := by decide +kernel

private theorem box12271_15_gram65_run : box12271_15_gram64_left.bind (run row12271Orientation.signs 13 0xb630632060b770b360b3605270b850b865a787b3a5b375b380b3) = box12271_15_gram65_run0 :=
  box12271_15_gram65_run0_eq

def box12271_15_gram65 : Tree 12 := .close 13 0xb630632060b770b360b3605270b850b865a787b3a5b375b380b3
private theorem box12271_15_gram65_checked : box12271_15_gram65.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram64_left = true :=
  Tree.checkToFrom_close_eq box12271_15_gram65_run (by decide +kernel)

private def box12271_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram64_right.bind (run row12271Orientation.signs 1 0xb630))).map Grid.toRows)
private def box12271_15_gram66_run0 : Option (Grid 12) := box12271_15_gram66_run0Rows.map Grid.ofRows
private theorem box12271_15_gram66_run0_eq : (box12271_15_gram64_right.bind (run row12271Orientation.signs 1 0xb630)) = box12271_15_gram66_run0 := by decide +kernel

private theorem box12271_15_gram66_run : box12271_15_gram64_right.bind (run row12271Orientation.signs 1 0xb630) = box12271_15_gram66_run0 :=
  box12271_15_gram66_run0_eq

def box12271_15_gram66 : Tree 12 := .close 1 0xb630
private theorem box12271_15_gram66_checked : box12271_15_gram66.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram64_right = true :=
  Tree.checkToFrom_close_eq box12271_15_gram66_run (by decide +kernel)

def box12271_15_gram64 : Tree 12 := .split 2 0x605250b8 3 11 (-117705448095290) box12271_15_gram65 box12271_15_gram66
private theorem box12271_15_gram64_checked : box12271_15_gram64.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram63_left = true :=
  Tree.checkToFrom_split_eq box12271_15_gram64_run box12271_15_gram64_left_eq box12271_15_gram64_right_eq box12271_15_gram65_checked box12271_15_gram66_checked

private def box12271_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram63_right.bind (run row12271Orientation.signs 3 0x6052512050b8))).map Grid.toRows)
private def box12271_15_gram67_run0 : Option (Grid 12) := box12271_15_gram67_run0Rows.map Grid.ofRows
private theorem box12271_15_gram67_run0_eq : (box12271_15_gram63_right.bind (run row12271Orientation.signs 3 0x6052512050b8)) = box12271_15_gram67_run0 := by decide +kernel

private theorem box12271_15_gram67_run : box12271_15_gram63_right.bind (run row12271Orientation.signs 3 0x6052512050b8) = box12271_15_gram67_run0 :=
  box12271_15_gram67_run0_eq

private def box12271_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram67_run0 0 0 3 11 (-117705448095290) false).map Grid.toRows)
private def box12271_15_gram67_left : Option (Grid 12) := box12271_15_gram67_leftRows.map Grid.ofRows
private theorem box12271_15_gram67_left_eq : splitChild? row12271Orientation.signs box12271_15_gram67_run0 0 0 3 11 (-117705448095290) false = box12271_15_gram67_left := by decide +kernel

private def box12271_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram67_run0 0 0 3 11 (-117705448095290) true).map Grid.toRows)
private def box12271_15_gram67_right : Option (Grid 12) := box12271_15_gram67_rightRows.map Grid.ofRows
private theorem box12271_15_gram67_right_eq : splitChild? row12271Orientation.signs box12271_15_gram67_run0 0 0 3 11 (-117705448095290) true = box12271_15_gram67_right := by decide +kernel

private def box12271_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram67_left.bind (run row12271Orientation.signs 28 0x61b7b1a771a5a1945193a183816391b061b051b0613090b6b1936052903165a791a4a9b3a5b3a183817075b853b8a8b7a3b787b370b3b130))).map Grid.toRows)
private def box12271_15_gram68_run0 : Option (Grid 12) := box12271_15_gram68_run0Rows.map Grid.ofRows
private theorem box12271_15_gram68_run0_eq : (box12271_15_gram67_left.bind (run row12271Orientation.signs 28 0x61b7b1a771a5a1945193a183816391b061b051b0613090b6b1936052903165a791a4a9b3a5b3a183817075b853b8a8b7a3b787b370b3b130)) = box12271_15_gram68_run0 := by decide +kernel

private theorem box12271_15_gram68_run : box12271_15_gram67_left.bind (run row12271Orientation.signs 28 0x61b7b1a771a5a1945193a183816391b061b051b0613090b6b1936052903165a791a4a9b3a5b3a183817075b853b8a8b7a3b787b370b3b130) = box12271_15_gram68_run0 :=
  box12271_15_gram68_run0_eq

def box12271_15_gram68 : Tree 12 := .close 28 0x61b7b1a771a5a1945193a183816391b061b051b0613090b6b1936052903165a791a4a9b3a5b3a183817075b853b8a8b7a3b787b370b3b130
private theorem box12271_15_gram68_checked : box12271_15_gram68.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram67_left = true :=
  Tree.checkToFrom_close_eq box12271_15_gram68_run (by decide +kernel)

private def box12271_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram67_right.bind (run row12271Orientation.signs 24 0x931090b691a4a9b360b3a1839083916381636052613093b863b8a8b7a3b793b763b765a787b3a6b3a5b375b380b350b3))).map Grid.toRows)
private def box12271_15_gram69_run0 : Option (Grid 12) := box12271_15_gram69_run0Rows.map Grid.ofRows
private theorem box12271_15_gram69_run0_eq : (box12271_15_gram67_right.bind (run row12271Orientation.signs 24 0x931090b691a4a9b360b3a1839083916381636052613093b863b8a8b7a3b793b763b765a787b3a6b3a5b375b380b350b3)) = box12271_15_gram69_run0 := by decide +kernel

private theorem box12271_15_gram69_run : box12271_15_gram67_right.bind (run row12271Orientation.signs 24 0x931090b691a4a9b360b3a1839083916381636052613093b863b8a8b7a3b793b763b765a787b3a6b3a5b375b380b350b3) = box12271_15_gram69_run0 :=
  box12271_15_gram69_run0_eq

def box12271_15_gram69 : Tree 12 := .close 24 0x931090b691a4a9b360b3a1839083916381636052613093b863b8a8b7a3b793b763b765a787b3a6b3a5b375b380b350b3
private theorem box12271_15_gram69_checked : box12271_15_gram69.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram67_right = true :=
  Tree.checkToFrom_close_eq box12271_15_gram69_run (by decide +kernel)

def box12271_15_gram67 : Tree 12 := .split 3 0x6052512050b8 3 11 (-117705448095290) box12271_15_gram68 box12271_15_gram69
private theorem box12271_15_gram67_checked : box12271_15_gram67.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram63_right = true :=
  Tree.checkToFrom_split_eq box12271_15_gram67_run box12271_15_gram67_left_eq box12271_15_gram67_right_eq box12271_15_gram68_checked box12271_15_gram69_checked

def box12271_15_gram63 : Tree 12 := .split 5 0x65a7a5b353b8a3b7a6b3 0 11 (44933377455718) box12271_15_gram64 box12271_15_gram67
private theorem box12271_15_gram63_checked : box12271_15_gram63.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box12271_15_gram63_run box12271_15_gram63_left_eq box12271_15_gram63_right_eq box12271_15_gram64_checked box12271_15_gram67_checked

private def box12271_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram62_right.bind (run row12271Orientation.signs 2 0x807687b3))).map Grid.toRows)
private def box12271_15_gram70_run0 : Option (Grid 12) := box12271_15_gram70_run0Rows.map Grid.ofRows
private theorem box12271_15_gram70_run0_eq : (box12271_15_gram62_right.bind (run row12271Orientation.signs 2 0x807687b3)) = box12271_15_gram70_run0 := by decide +kernel

private theorem box12271_15_gram70_run : box12271_15_gram62_right.bind (run row12271Orientation.signs 2 0x807687b3) = box12271_15_gram70_run0 :=
  box12271_15_gram70_run0_eq

def box12271_15_gram70 : Tree 12 := .close 2 0x807687b3
private theorem box12271_15_gram70_checked : box12271_15_gram70.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram62_right = true :=
  Tree.checkToFrom_close_eq box12271_15_gram70_run (by decide +kernel)

def box12271_15_gram62 : Tree 12 := .split 0 0x0 3 11 (-101566476930783) box12271_15_gram63 box12271_15_gram70
private theorem box12271_15_gram62_checked : box12271_15_gram62.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram61_left = true :=
  Tree.checkToFrom_split_eq box12271_15_gram62_run box12271_15_gram62_left_eq box12271_15_gram62_right_eq box12271_15_gram63_checked box12271_15_gram70_checked

private def box12271_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram61_right.bind (run row12271Orientation.signs 2 0x90b8b120))).map Grid.toRows)
private def box12271_15_gram71_run0 : Option (Grid 12) := box12271_15_gram71_run0Rows.map Grid.ofRows
private theorem box12271_15_gram71_run0_eq : (box12271_15_gram61_right.bind (run row12271Orientation.signs 2 0x90b8b120)) = box12271_15_gram71_run0 := by decide +kernel

private theorem box12271_15_gram71_run : box12271_15_gram61_right.bind (run row12271Orientation.signs 2 0x90b8b120) = box12271_15_gram71_run0 :=
  box12271_15_gram71_run0_eq

private def box12271_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram71_run0 0 0 3 11 (-101566476930783) false).map Grid.toRows)
private def box12271_15_gram71_left : Option (Grid 12) := box12271_15_gram71_leftRows.map Grid.ofRows
private theorem box12271_15_gram71_left_eq : splitChild? row12271Orientation.signs box12271_15_gram71_run0 0 0 3 11 (-101566476930783) false = box12271_15_gram71_left := by decide +kernel

private def box12271_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram71_run0 0 0 3 11 (-101566476930783) true).map Grid.toRows)
private def box12271_15_gram71_right : Option (Grid 12) := box12271_15_gram71_rightRows.map Grid.ofRows
private theorem box12271_15_gram71_right_eq : splitChild? row12271Orientation.signs box12271_15_gram71_run0 0 0 3 11 (-101566476930783) true = box12271_15_gram71_right := by decide +kernel

private def box12271_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram71_left.bind (run row12271Orientation.signs 6 0xa9b3a5b3978353b8a3b787b3))).map Grid.toRows)
private def box12271_15_gram72_run0 : Option (Grid 12) := box12271_15_gram72_run0Rows.map Grid.ofRows
private theorem box12271_15_gram72_run0_eq : (box12271_15_gram71_left.bind (run row12271Orientation.signs 6 0xa9b3a5b3978353b8a3b787b3)) = box12271_15_gram72_run0 := by decide +kernel

private theorem box12271_15_gram72_run : box12271_15_gram71_left.bind (run row12271Orientation.signs 6 0xa9b3a5b3978353b8a3b787b3) = box12271_15_gram72_run0 :=
  box12271_15_gram72_run0_eq

private def box12271_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram72_run0 0 0 0 11 (92009228939638) false).map Grid.toRows)
private def box12271_15_gram72_left : Option (Grid 12) := box12271_15_gram72_leftRows.map Grid.ofRows
private theorem box12271_15_gram72_left_eq : splitChild? row12271Orientation.signs box12271_15_gram72_run0 0 0 0 11 (92009228939638) false = box12271_15_gram72_left := by decide +kernel

private def box12271_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram72_run0 0 0 0 11 (92009228939638) true).map Grid.toRows)
private def box12271_15_gram72_right : Option (Grid 12) := box12271_15_gram72_rightRows.map Grid.ofRows
private theorem box12271_15_gram72_right_eq : splitChild? row12271Orientation.signs box12271_15_gram72_run0 0 0 0 11 (92009228939638) true = box12271_15_gram72_right := by decide +kernel

private def box12271_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram72_left.bind (run row12271Orientation.signs 3 0x512050b8b130))).map Grid.toRows)
private def box12271_15_gram73_run0 : Option (Grid 12) := box12271_15_gram73_run0Rows.map Grid.ofRows
private theorem box12271_15_gram73_run0_eq : (box12271_15_gram72_left.bind (run row12271Orientation.signs 3 0x512050b8b130)) = box12271_15_gram73_run0 := by decide +kernel

private theorem box12271_15_gram73_run : box12271_15_gram72_left.bind (run row12271Orientation.signs 3 0x512050b8b130) = box12271_15_gram73_run0 :=
  box12271_15_gram73_run0_eq

private def box12271_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram73_run0 0 0 3 11 (-117705448095290) false).map Grid.toRows)
private def box12271_15_gram73_left : Option (Grid 12) := box12271_15_gram73_leftRows.map Grid.ofRows
private theorem box12271_15_gram73_left_eq : splitChild? row12271Orientation.signs box12271_15_gram73_run0 0 0 3 11 (-117705448095290) false = box12271_15_gram73_left := by decide +kernel

private def box12271_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram73_run0 0 0 3 11 (-117705448095290) true).map Grid.toRows)
private def box12271_15_gram73_right : Option (Grid 12) := box12271_15_gram73_rightRows.map Grid.ofRows
private theorem box12271_15_gram73_right_eq : splitChild? row12271Orientation.signs box12271_15_gram73_run0 0 0 3 11 (-117705448095290) true = box12271_15_gram73_right := by decide +kernel

private def box12271_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram73_left.bind (run row12271Orientation.signs 18 0x971091a4a9b39783a1837183708390318170a8b7a3b791a4a9b387b370b3a15351b0b130))).map Grid.toRows)
private def box12271_15_gram74_run0 : Option (Grid 12) := box12271_15_gram74_run0Rows.map Grid.ofRows
private theorem box12271_15_gram74_run0_eq : (box12271_15_gram73_left.bind (run row12271Orientation.signs 18 0x971091a4a9b39783a1837183708390318170a8b7a3b791a4a9b387b370b3a15351b0b130)) = box12271_15_gram74_run0 := by decide +kernel

private theorem box12271_15_gram74_run : box12271_15_gram73_left.bind (run row12271Orientation.signs 18 0x971091a4a9b39783a1837183708390318170a8b7a3b791a4a9b387b370b3a15351b0b130) = box12271_15_gram74_run0 :=
  box12271_15_gram74_run0_eq

def box12271_15_gram74 : Tree 12 := .close 18 0x971091a4a9b39783a1837183708390318170a8b7a3b791a4a9b387b370b3a15351b0b130
private theorem box12271_15_gram74_checked : box12271_15_gram74.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram73_left = true :=
  Tree.checkToFrom_close_eq box12271_15_gram74_run (by decide +kernel)

private def box12271_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram73_right.bind (run row12271Orientation.signs 32 0x109771b6b19691a4619470b3a183816381536152b09170919071903191b051b021b0b9106497b197519791a4a9b365b374a39783a1839083817075b893b863b853b8a8b7a3b793b763b787b370b3))).map Grid.toRows)
private def box12271_15_gram75_run0 : Option (Grid 12) := box12271_15_gram75_run0Rows.map Grid.ofRows
private theorem box12271_15_gram75_run0_eq : (box12271_15_gram73_right.bind (run row12271Orientation.signs 32 0x109771b6b19691a4619470b3a183816381536152b09170919071903191b051b021b0b9106497b197519791a4a9b365b374a39783a1839083817075b893b863b853b8a8b7a3b793b763b787b370b3)) = box12271_15_gram75_run0 := by decide +kernel

private def box12271_15_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram75_run0.bind (run row12271Orientation.signs 7 0x109771b6b19691a4619470b3a183))).map Grid.toRows)
private def box12271_15_gram75_run32 : Option (Grid 12) := box12271_15_gram75_run32Rows.map Grid.ofRows
private theorem box12271_15_gram75_run32_eq : (box12271_15_gram75_run0.bind (run row12271Orientation.signs 7 0x109771b6b19691a4619470b3a183)) = box12271_15_gram75_run32 := by decide +kernel

private theorem box12271_15_gram75_run : box12271_15_gram73_right.bind (run row12271Orientation.signs 39 0x109771b6b19691a4619470b3a183816381536152b09170919071903191b051b021b0b9106497b197519791a4a9b365b374a39783a1839083817075b893b863b853b8a8b7a3b793b763b787b370b3) = box12271_15_gram75_run32 :=
  run_from_eq row12271Orientation.signs 32 7 0x109771b6b19691a4619470b3a183816381536152b09170919071903191b051b021b0b9106497b197519791a4a9b365b374a39783a1839083817075b893b863b853b8a8b7a3b793b763b787b370b3 box12271_15_gram75_run0_eq (box12271_15_gram75_run32_eq)

def box12271_15_gram75 : Tree 12 := .close 39 0x109771b6b19691a4619470b3a183816381536152b09170919071903191b051b021b0b9106497b197519791a4a9b365b374a39783a1839083817075b893b863b853b8a8b7a3b793b763b787b370b3
private theorem box12271_15_gram75_checked : box12271_15_gram75.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram73_right = true :=
  Tree.checkToFrom_close_eq box12271_15_gram75_run (by decide +kernel)

def box12271_15_gram73 : Tree 12 := .split 3 0x512050b8b130 3 11 (-117705448095290) box12271_15_gram74 box12271_15_gram75
private theorem box12271_15_gram73_checked : box12271_15_gram73.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram72_left = true :=
  Tree.checkToFrom_split_eq box12271_15_gram73_run box12271_15_gram73_left_eq box12271_15_gram73_right_eq box12271_15_gram74_checked box12271_15_gram75_checked

private def box12271_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram72_right.bind (run row12271Orientation.signs 32 0x7152753272919271726197212130321061b992b872b832a8a2b582b591a4a1839183a2b051b021b081706130b21060b850b861b751b3a0b370b321b0b130b120))).map Grid.toRows)
private def box12271_15_gram76_run0 : Option (Grid 12) := box12271_15_gram76_run0Rows.map Grid.ofRows
private theorem box12271_15_gram76_run0_eq : (box12271_15_gram72_right.bind (run row12271Orientation.signs 32 0x7152753272919271726197212130321061b992b872b832a8a2b582b591a4a1839183a2b051b021b081706130b21060b850b861b751b3a0b370b321b0b130b120)) = box12271_15_gram76_run0 := by decide +kernel

private theorem box12271_15_gram76_run : box12271_15_gram72_right.bind (run row12271Orientation.signs 32 0x7152753272919271726197212130321061b992b872b832a8a2b582b591a4a1839183a2b051b021b081706130b21060b850b861b751b3a0b370b321b0b130b120) = box12271_15_gram76_run0 :=
  box12271_15_gram76_run0_eq

def box12271_15_gram76 : Tree 12 := .close 32 0x7152753272919271726197212130321061b992b872b832a8a2b582b591a4a1839183a2b051b021b081706130b21060b850b861b751b3a0b370b321b0b130b120
private theorem box12271_15_gram76_checked : box12271_15_gram76.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram72_right = true :=
  Tree.checkToFrom_close_eq box12271_15_gram76_run (by decide +kernel)

def box12271_15_gram72 : Tree 12 := .split 6 0xa9b3a5b3978353b8a3b787b3 0 11 (92009228939638) box12271_15_gram73 box12271_15_gram76
private theorem box12271_15_gram72_checked : box12271_15_gram72.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram71_left = true :=
  Tree.checkToFrom_split_eq box12271_15_gram72_run box12271_15_gram72_left_eq box12271_15_gram72_right_eq box12271_15_gram73_checked box12271_15_gram76_checked

private def box12271_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram71_right.bind (run row12271Orientation.signs 2 0x807687b3))).map Grid.toRows)
private def box12271_15_gram77_run0 : Option (Grid 12) := box12271_15_gram77_run0Rows.map Grid.ofRows
private theorem box12271_15_gram77_run0_eq : (box12271_15_gram71_right.bind (run row12271Orientation.signs 2 0x807687b3)) = box12271_15_gram77_run0 := by decide +kernel

private theorem box12271_15_gram77_run : box12271_15_gram71_right.bind (run row12271Orientation.signs 2 0x807687b3) = box12271_15_gram77_run0 :=
  box12271_15_gram77_run0_eq

def box12271_15_gram77 : Tree 12 := .close 2 0x807687b3
private theorem box12271_15_gram77_checked : box12271_15_gram77.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box12271_15_gram77_run (by decide +kernel)

def box12271_15_gram71 : Tree 12 := .split 2 0x90b8b120 3 11 (-101566476930783) box12271_15_gram72 box12271_15_gram77
private theorem box12271_15_gram71_checked : box12271_15_gram71.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box12271_15_gram71_run box12271_15_gram71_left_eq box12271_15_gram71_right_eq box12271_15_gram72_checked box12271_15_gram77_checked

def box12271_15_gram61 : Tree 12 := .split 5 0xb38693b863b893b763b7 0 11 (68471303197678) box12271_15_gram62 box12271_15_gram71
private theorem box12271_15_gram61_checked : box12271_15_gram61.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram43_right = true :=
  Tree.checkToFrom_split_eq box12271_15_gram61_run box12271_15_gram61_left_eq box12271_15_gram61_right_eq box12271_15_gram62_checked box12271_15_gram71_checked

def box12271_15_gram43 : Tree 12 := .split 0 0x0 3 11 (-133844419259797) box12271_15_gram44 box12271_15_gram61
private theorem box12271_15_gram43_checked : box12271_15_gram43.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram42_left = true :=
  Tree.checkToFrom_split_eq box12271_15_gram43_run box12271_15_gram43_left_eq box12271_15_gram43_right_eq box12271_15_gram44_checked box12271_15_gram61_checked

private def box12271_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram42_right.bind (run row12271Orientation.signs 32 0x51b8b19881b7b1a751a7519791a4a194a5b395b351b39783a183a941913093b8a9b7a3b793b7b386a1839071978091708170b31070b997b890b863b790b780b6b086867387b0b320b120))).map Grid.toRows)
private def box12271_15_gram78_run0 : Option (Grid 12) := box12271_15_gram78_run0Rows.map Grid.ofRows
private theorem box12271_15_gram78_run0_eq : (box12271_15_gram42_right.bind (run row12271Orientation.signs 32 0x51b8b19881b7b1a751a7519791a4a194a5b395b351b39783a183a941913093b8a9b7a3b793b7b386a1839071978091708170b31070b997b890b863b790b780b6b086867387b0b320b120)) = box12271_15_gram78_run0 := by decide +kernel

private def box12271_15_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram78_run0.bind (run row12271Orientation.signs 5 0x51b8b19881b7b1a751a7))).map Grid.toRows)
private def box12271_15_gram78_run32 : Option (Grid 12) := box12271_15_gram78_run32Rows.map Grid.ofRows
private theorem box12271_15_gram78_run32_eq : (box12271_15_gram78_run0.bind (run row12271Orientation.signs 5 0x51b8b19881b7b1a751a7)) = box12271_15_gram78_run32 := by decide +kernel

private theorem box12271_15_gram78_run : box12271_15_gram42_right.bind (run row12271Orientation.signs 37 0x51b8b19881b7b1a751a7519791a4a194a5b395b351b39783a183a941913093b8a9b7a3b793b7b386a1839071978091708170b31070b997b890b863b790b780b6b086867387b0b320b120) = box12271_15_gram78_run32 :=
  run_from_eq row12271Orientation.signs 32 5 0x51b8b19881b7b1a751a7519791a4a194a5b395b351b39783a183a941913093b8a9b7a3b793b7b386a1839071978091708170b31070b997b890b863b790b780b6b086867387b0b320b120 box12271_15_gram78_run0_eq (box12271_15_gram78_run32_eq)

def box12271_15_gram78 : Tree 12 := .close 37 0x51b8b19881b7b1a751a7519791a4a194a5b395b351b39783a183a941913093b8a9b7a3b793b7b386a1839071978091708170b31070b997b890b863b790b780b6b086867387b0b320b120
private theorem box12271_15_gram78_checked : box12271_15_gram78.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box12271_15_gram78_run (by decide +kernel)

def box12271_15_gram42 : Tree 12 := .split 1 0x90b8 0 11 (115547154681598) box12271_15_gram43 box12271_15_gram78
theorem box12271_15_gram42_checked : box12271_15_gram42.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box12271_15_gram42_run box12271_15_gram42_left_eq box12271_15_gram42_right_eq box12271_15_gram43_checked box12271_15_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
