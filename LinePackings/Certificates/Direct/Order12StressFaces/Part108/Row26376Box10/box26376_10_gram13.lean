module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box10.Bounds

/-! # Gram checks for row 26376 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram12_left.bind (run row26376Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box26376_10_gram13_run0 : Option (Grid 12) := box26376_10_gram13_run0Rows.map Grid.ofRows
private theorem box26376_10_gram13_run0_eq : (box26376_10_gram12_left.bind (run row26376Orientation.signs 1 0xa3b8)) = box26376_10_gram13_run0 := by decide +kernel

private theorem box26376_10_gram13_run : box26376_10_gram12_left.bind (run row26376Orientation.signs 1 0xa3b8) = box26376_10_gram13_run0 :=
  box26376_10_gram13_run0_eq

private def box26376_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram13_run0 0 0 1 11 (112248724932610) false).map Grid.toRows)
private def box26376_10_gram13_left : Option (Grid 12) := box26376_10_gram13_leftRows.map Grid.ofRows
private theorem box26376_10_gram13_left_eq : splitChild? row26376Orientation.signs box26376_10_gram13_run0 0 0 1 11 (112248724932610) false = box26376_10_gram13_left := by decide +kernel

private def box26376_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram13_run0 0 0 1 11 (112248724932610) true).map Grid.toRows)
private def box26376_10_gram13_right : Option (Grid 12) := box26376_10_gram13_rightRows.map Grid.ofRows
private theorem box26376_10_gram13_right_eq : splitChild? row26376Orientation.signs box26376_10_gram13_run0 0 0 1 11 (112248724932610) true = box26376_10_gram13_right := by decide +kernel

private def box26376_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram13_left.bind (run row26376Orientation.signs 3 0xa395a9b191b5))).map Grid.toRows)
private def box26376_10_gram14_run0 : Option (Grid 12) := box26376_10_gram14_run0Rows.map Grid.ofRows
private theorem box26376_10_gram14_run0_eq : (box26376_10_gram13_left.bind (run row26376Orientation.signs 3 0xa395a9b191b5)) = box26376_10_gram14_run0 := by decide +kernel

private theorem box26376_10_gram14_run : box26376_10_gram13_left.bind (run row26376Orientation.signs 3 0xa395a9b191b5) = box26376_10_gram14_run0 :=
  box26376_10_gram14_run0_eq

private def box26376_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram14_run0 0 0 3 11 (-84105940592910) false).map Grid.toRows)
private def box26376_10_gram14_left : Option (Grid 12) := box26376_10_gram14_leftRows.map Grid.ofRows
private theorem box26376_10_gram14_left_eq : splitChild? row26376Orientation.signs box26376_10_gram14_run0 0 0 3 11 (-84105940592910) false = box26376_10_gram14_left := by decide +kernel

private def box26376_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram14_run0 0 0 3 11 (-84105940592910) true).map Grid.toRows)
private def box26376_10_gram14_right : Option (Grid 12) := box26376_10_gram14_rightRows.map Grid.ofRows
private theorem box26376_10_gram14_right_eq : splitChild? row26376Orientation.signs box26376_10_gram14_run0 0 0 3 11 (-84105940592910) true = box26376_10_gram14_right := by decide +kernel

private def box26376_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram14_left.bind (run row26376Orientation.signs 8 0xb9a3ba93ba83a3b8a395a9b3ba83ba53))).map Grid.toRows)
private def box26376_10_gram15_run0 : Option (Grid 12) := box26376_10_gram15_run0Rows.map Grid.ofRows
private theorem box26376_10_gram15_run0_eq : (box26376_10_gram14_left.bind (run row26376Orientation.signs 8 0xb9a3ba93ba83a3b8a395a9b3ba83ba53)) = box26376_10_gram15_run0 := by decide +kernel

private theorem box26376_10_gram15_run : box26376_10_gram14_left.bind (run row26376Orientation.signs 8 0xb9a3ba93ba83a3b8a395a9b3ba83ba53) = box26376_10_gram15_run0 :=
  box26376_10_gram15_run0_eq

def box26376_10_gram15 : Tree 12 := .close 8 0xb9a3ba93ba83a3b8a395a9b3ba83ba53
private theorem box26376_10_gram15_checked : box26376_10_gram15.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box26376_10_gram15_run (by decide +kernel)

private def box26376_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram14_right.bind (run row26376Orientation.signs 4 0xa9b3ba83a395a9b3))).map Grid.toRows)
private def box26376_10_gram16_run0 : Option (Grid 12) := box26376_10_gram16_run0Rows.map Grid.ofRows
private theorem box26376_10_gram16_run0_eq : (box26376_10_gram14_right.bind (run row26376Orientation.signs 4 0xa9b3ba83a395a9b3)) = box26376_10_gram16_run0 := by decide +kernel

private theorem box26376_10_gram16_run : box26376_10_gram14_right.bind (run row26376Orientation.signs 4 0xa9b3ba83a395a9b3) = box26376_10_gram16_run0 :=
  box26376_10_gram16_run0_eq

private def box26376_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram16_run0 0 0 1 11 (99165437788760) false).map Grid.toRows)
private def box26376_10_gram16_left : Option (Grid 12) := box26376_10_gram16_leftRows.map Grid.ofRows
private theorem box26376_10_gram16_left_eq : splitChild? row26376Orientation.signs box26376_10_gram16_run0 0 0 1 11 (99165437788760) false = box26376_10_gram16_left := by decide +kernel

private def box26376_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram16_run0 0 0 1 11 (99165437788760) true).map Grid.toRows)
private def box26376_10_gram16_right : Option (Grid 12) := box26376_10_gram16_rightRows.map Grid.ofRows
private theorem box26376_10_gram16_right_eq : splitChild? row26376Orientation.signs box26376_10_gram16_run0 0 0 1 11 (99165437788760) true = box26376_10_gram16_right := by decide +kernel

private def box26376_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram16_left.bind (run row26376Orientation.signs 9 0xb3a9a3b8b3a8b9a5a9b3ba83ba53a39553b1))).map Grid.toRows)
private def box26376_10_gram17_run0 : Option (Grid 12) := box26376_10_gram17_run0Rows.map Grid.ofRows
private theorem box26376_10_gram17_run0_eq : (box26376_10_gram16_left.bind (run row26376Orientation.signs 9 0xb3a9a3b8b3a8b9a5a9b3ba83ba53a39553b1)) = box26376_10_gram17_run0 := by decide +kernel

private theorem box26376_10_gram17_run : box26376_10_gram16_left.bind (run row26376Orientation.signs 9 0xb3a9a3b8b3a8b9a5a9b3ba83ba53a39553b1) = box26376_10_gram17_run0 :=
  box26376_10_gram17_run0_eq

def box26376_10_gram17 : Tree 12 := .close 9 0xb3a9a3b8b3a8b9a5a9b3ba83ba53a39553b1
private theorem box26376_10_gram17_checked : box26376_10_gram17.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box26376_10_gram17_run (by decide +kernel)

private def box26376_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram16_right.bind (run row26376Orientation.signs 12 0xb3a9a3b8a9b3ba93ba83a3b8b9a5a9b3ba83ba53a39553b1))).map Grid.toRows)
private def box26376_10_gram18_run0 : Option (Grid 12) := box26376_10_gram18_run0Rows.map Grid.ofRows
private theorem box26376_10_gram18_run0_eq : (box26376_10_gram16_right.bind (run row26376Orientation.signs 12 0xb3a9a3b8a9b3ba93ba83a3b8b9a5a9b3ba83ba53a39553b1)) = box26376_10_gram18_run0 := by decide +kernel

private theorem box26376_10_gram18_run : box26376_10_gram16_right.bind (run row26376Orientation.signs 12 0xb3a9a3b8a9b3ba93ba83a3b8b9a5a9b3ba83ba53a39553b1) = box26376_10_gram18_run0 :=
  box26376_10_gram18_run0_eq

def box26376_10_gram18 : Tree 12 := .close 12 0xb3a9a3b8a9b3ba93ba83a3b8b9a5a9b3ba83ba53a39553b1
private theorem box26376_10_gram18_checked : box26376_10_gram18.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box26376_10_gram18_run (by decide +kernel)

def box26376_10_gram16 : Tree 12 := .split 4 0xa9b3ba83a395a9b3 1 11 (99165437788760) box26376_10_gram17 box26376_10_gram18
private theorem box26376_10_gram16_checked : box26376_10_gram16.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box26376_10_gram16_run box26376_10_gram16_left_eq box26376_10_gram16_right_eq box26376_10_gram17_checked box26376_10_gram18_checked

def box26376_10_gram14 : Tree 12 := .split 3 0xa395a9b191b5 3 11 (-84105940592910) box26376_10_gram15 box26376_10_gram16
private theorem box26376_10_gram14_checked : box26376_10_gram14.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box26376_10_gram14_run box26376_10_gram14_left_eq box26376_10_gram14_right_eq box26376_10_gram15_checked box26376_10_gram16_checked

private def box26376_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram13_right.bind (run row26376Orientation.signs 32 0x32a9a9b8a3b892a7a297b9a598a593b4a9b398b3b9a3ba93ba83a953925385b1a2615261b431a6213250213085ba93baa3b8b3a892a7a297a6b5a1b5b9a5a395b16593b4ba935293ba83a953a653925365b152619841b43132502130a3b8b3a892a7a29791b5b9a598a5a3955293ba83ba53a953534132505410b3a892a7a39584b35293a95350b152615341b431b03132505410a3b892a7a297b165a9b3ba83ba5365b150b152615041b0312160a395b165a9b3ba8365b15461a3b832b661b5a395b165a9b3604365b163b1ba81b041))).map Grid.toRows)
private def box26376_10_gram19_run0 : Option (Grid 12) := box26376_10_gram19_run0Rows.map Grid.ofRows
private theorem box26376_10_gram19_run0_eq : (box26376_10_gram13_right.bind (run row26376Orientation.signs 32 0x32a9a9b8a3b892a7a297b9a598a593b4a9b398b3b9a3ba93ba83a953925385b1a2615261b431a6213250213085ba93baa3b8b3a892a7a297a6b5a1b5b9a5a395b16593b4ba935293ba83a953a653925365b152619841b43132502130a3b8b3a892a7a29791b5b9a598a5a3955293ba83ba53a953534132505410b3a892a7a39584b35293a95350b152615341b431b03132505410a3b892a7a297b165a9b3ba83ba5365b150b152615041b0312160a395b165a9b3ba8365b15461a3b832b661b5a395b165a9b3604365b163b1ba81b041)) = box26376_10_gram19_run0 := by decide +kernel

private def box26376_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram19_run0.bind (run row26376Orientation.signs 32 0x32a9a9b8a3b892a7a297b9a598a593b4a9b398b3b9a3ba93ba83a953925385b1a2615261b431a6213250213085ba93baa3b8b3a892a7a297a6b5a1b5b9a5a395b16593b4ba935293ba83a953a653925365b152619841b43132502130a3b8b3a892a7a29791b5b9a598a5a3955293ba83ba53a953534132505410b3a892a7a39584b35293a95350b152615341b431b031))).map Grid.toRows)
private def box26376_10_gram19_run32 : Option (Grid 12) := box26376_10_gram19_run32Rows.map Grid.ofRows
private theorem box26376_10_gram19_run32_eq : (box26376_10_gram19_run0.bind (run row26376Orientation.signs 32 0x32a9a9b8a3b892a7a297b9a598a593b4a9b398b3b9a3ba93ba83a953925385b1a2615261b431a6213250213085ba93baa3b8b3a892a7a297a6b5a1b5b9a5a395b16593b4ba935293ba83a953a653925365b152619841b43132502130a3b8b3a892a7a29791b5b9a598a5a3955293ba83ba53a953534132505410b3a892a7a39584b35293a95350b152615341b431b031)) = box26376_10_gram19_run32 := by decide +kernel

private def box26376_10_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram19_run32.bind (run row26376Orientation.signs 32 0x32a9a9b8a3b892a7a297b9a598a593b4a9b398b3b9a3ba93ba83a953925385b1a2615261b431a6213250213085ba93baa3b8b3a892a7a297a6b5a1b5b9a5a395b16593b4ba935293ba83a953a6539253))).map Grid.toRows)
private def box26376_10_gram19_run64 : Option (Grid 12) := box26376_10_gram19_run64Rows.map Grid.ofRows
private theorem box26376_10_gram19_run64_eq : (box26376_10_gram19_run32.bind (run row26376Orientation.signs 32 0x32a9a9b8a3b892a7a297b9a598a593b4a9b398b3b9a3ba93ba83a953925385b1a2615261b431a6213250213085ba93baa3b8b3a892a7a297a6b5a1b5b9a5a395b16593b4ba935293ba83a953a6539253)) = box26376_10_gram19_run64 := by decide +kernel

private def box26376_10_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram19_run64.bind (run row26376Orientation.signs 8 0x32a9a9b8a3b892a7a297b9a598a593b4))).map Grid.toRows)
private def box26376_10_gram19_run96 : Option (Grid 12) := box26376_10_gram19_run96Rows.map Grid.ofRows
private theorem box26376_10_gram19_run96_eq : (box26376_10_gram19_run64.bind (run row26376Orientation.signs 8 0x32a9a9b8a3b892a7a297b9a598a593b4)) = box26376_10_gram19_run96 := by decide +kernel

private theorem box26376_10_gram19_run : box26376_10_gram13_right.bind (run row26376Orientation.signs 104 0x32a9a9b8a3b892a7a297b9a598a593b4a9b398b3b9a3ba93ba83a953925385b1a2615261b431a6213250213085ba93baa3b8b3a892a7a297a6b5a1b5b9a5a395b16593b4ba935293ba83a953a653925365b152619841b43132502130a3b8b3a892a7a29791b5b9a598a5a3955293ba83ba53a953534132505410b3a892a7a39584b35293a95350b152615341b431b03132505410a3b892a7a297b165a9b3ba83ba5365b150b152615041b0312160a395b165a9b3ba8365b15461a3b832b661b5a395b165a9b3604365b163b1ba81b041) = box26376_10_gram19_run96 :=
  run_from_eq row26376Orientation.signs 32 72 0x32a9a9b8a3b892a7a297b9a598a593b4a9b398b3b9a3ba93ba83a953925385b1a2615261b431a6213250213085ba93baa3b8b3a892a7a297a6b5a1b5b9a5a395b16593b4ba935293ba83a953a653925365b152619841b43132502130a3b8b3a892a7a29791b5b9a598a5a3955293ba83ba53a953534132505410b3a892a7a39584b35293a95350b152615341b431b03132505410a3b892a7a297b165a9b3ba83ba5365b150b152615041b0312160a395b165a9b3ba8365b15461a3b832b661b5a395b165a9b3604365b163b1ba81b041 box26376_10_gram19_run0_eq (run_from_eq row26376Orientation.signs 32 40 0x32a9a9b8a3b892a7a297b9a598a593b4a9b398b3b9a3ba93ba83a953925385b1a2615261b431a6213250213085ba93baa3b8b3a892a7a297a6b5a1b5b9a5a395b16593b4ba935293ba83a953a653925365b152619841b43132502130a3b8b3a892a7a29791b5b9a598a5a3955293ba83ba53a953534132505410b3a892a7a39584b35293a95350b152615341b431b031 box26376_10_gram19_run32_eq (run_from_eq row26376Orientation.signs 32 8 0x32a9a9b8a3b892a7a297b9a598a593b4a9b398b3b9a3ba93ba83a953925385b1a2615261b431a6213250213085ba93baa3b8b3a892a7a297a6b5a1b5b9a5a395b16593b4ba935293ba83a953a6539253 box26376_10_gram19_run64_eq (box26376_10_gram19_run96_eq)))

def box26376_10_gram19 : Tree 12 := .close 104 0x32a9a9b8a3b892a7a297b9a598a593b4a9b398b3b9a3ba93ba83a953925385b1a2615261b431a6213250213085ba93baa3b8b3a892a7a297a6b5a1b5b9a5a395b16593b4ba935293ba83a953a653925365b152619841b43132502130a3b8b3a892a7a29791b5b9a598a5a3955293ba83ba53a953534132505410b3a892a7a39584b35293a95350b152615341b431b03132505410a3b892a7a297b165a9b3ba83ba5365b150b152615041b0312160a395b165a9b3ba8365b15461a3b832b661b5a395b165a9b3604365b163b1ba81b041
private theorem box26376_10_gram19_checked : box26376_10_gram19.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box26376_10_gram19_run (by decide +kernel)

def box26376_10_gram13 : Tree 12 := .split 1 0xa3b8 1 11 (112248724932610) box26376_10_gram14 box26376_10_gram19
theorem box26376_10_gram13_checked : box26376_10_gram13.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box26376_10_gram13_run box26376_10_gram13_left_eq box26376_10_gram13_right_eq box26376_10_gram14_checked box26376_10_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
