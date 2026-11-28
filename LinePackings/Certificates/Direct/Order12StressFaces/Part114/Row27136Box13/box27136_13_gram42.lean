module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box13.Bounds

/-! # Gram checks for row 27136 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram41_left.bind (run row27136Orientation.signs 12 0x639490436497b1a57194a0947094a9749374a17471437043))).map Grid.toRows)
private def box27136_13_gram42_run0 : Option (Grid 12) := box27136_13_gram42_run0Rows.map Grid.ofRows
private theorem box27136_13_gram42_run0_eq : (box27136_13_gram41_left.bind (run row27136Orientation.signs 12 0x639490436497b1a57194a0947094a9749374a17471437043)) = box27136_13_gram42_run0 := by decide +kernel

private theorem box27136_13_gram42_run : box27136_13_gram41_left.bind (run row27136Orientation.signs 12 0x639490436497b1a57194a0947094a9749374a17471437043) = box27136_13_gram42_run0 :=
  box27136_13_gram42_run0_eq

private def box27136_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram42_run0 0 0 3 7 (131401637969664) false).map Grid.toRows)
private def box27136_13_gram42_left : Option (Grid 12) := box27136_13_gram42_leftRows.map Grid.ofRows
private theorem box27136_13_gram42_left_eq : splitChild? row27136Orientation.signs box27136_13_gram42_run0 0 0 3 7 (131401637969664) false = box27136_13_gram42_left := by decide +kernel

private def box27136_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram42_run0 0 0 3 7 (131401637969664) true).map Grid.toRows)
private def box27136_13_gram42_right : Option (Grid 12) := box27136_13_gram42_rightRows.map Grid.ofRows
private theorem box27136_13_gram42_right_eq : splitChild? row27136Orientation.signs box27136_13_gram42_run0 0 0 3 7 (131401637969664) true = box27136_13_gram42_right := by decide +kernel

private def box27136_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram42_left.bind (run row27136Orientation.signs 1 0x8473))).map Grid.toRows)
private def box27136_13_gram43_run0 : Option (Grid 12) := box27136_13_gram43_run0Rows.map Grid.ofRows
private theorem box27136_13_gram43_run0_eq : (box27136_13_gram42_left.bind (run row27136Orientation.signs 1 0x8473)) = box27136_13_gram43_run0 := by decide +kernel

private theorem box27136_13_gram43_run : box27136_13_gram42_left.bind (run row27136Orientation.signs 1 0x8473) = box27136_13_gram43_run0 :=
  box27136_13_gram43_run0_eq

private def box27136_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram43_run0 0 0 4 7 (-75670712087622) false).map Grid.toRows)
private def box27136_13_gram43_left : Option (Grid 12) := box27136_13_gram43_leftRows.map Grid.ofRows
private theorem box27136_13_gram43_left_eq : splitChild? row27136Orientation.signs box27136_13_gram43_run0 0 0 4 7 (-75670712087622) false = box27136_13_gram43_left := by decide +kernel

private def box27136_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram43_run0 0 0 4 7 (-75670712087622) true).map Grid.toRows)
private def box27136_13_gram43_right : Option (Grid 12) := box27136_13_gram43_rightRows.map Grid.ofRows
private theorem box27136_13_gram43_right_eq : splitChild? row27136Orientation.signs box27136_13_gram43_run0 0 0 4 7 (-75670712087622) true = box27136_13_gram43_right := by decide +kernel

private def box27136_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram43_left.bind (run row27136Orientation.signs 31 0x706276a960a9a697a6b3ba53ba51762063a960a9b198a697a974a174a074b9a397838143769260728491927121909740a974937491749074847371437043))).map Grid.toRows)
private def box27136_13_gram44_run0 : Option (Grid 12) := box27136_13_gram44_run0Rows.map Grid.ofRows
private theorem box27136_13_gram44_run0_eq : (box27136_13_gram43_left.bind (run row27136Orientation.signs 31 0x706276a960a9a697a6b3ba53ba51762063a960a9b198a697a974a174a074b9a397838143769260728491927121909740a974937491749074847371437043)) = box27136_13_gram44_run0 := by decide +kernel

private theorem box27136_13_gram44_run : box27136_13_gram43_left.bind (run row27136Orientation.signs 31 0x706276a960a9a697a6b3ba53ba51762063a960a9b198a697a974a174a074b9a397838143769260728491927121909740a974937491749074847371437043) = box27136_13_gram44_run0 :=
  box27136_13_gram44_run0_eq

def box27136_13_gram44 : Tree 12 := .close 31 0x706276a960a9a697a6b3ba53ba51762063a960a9b198a697a974a174a074b9a397838143769260728491927121909740a974937491749074847371437043
private theorem box27136_13_gram44_checked : box27136_13_gram44.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram43_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram44_run (by decide +kernel)

private def box27136_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram43_right.bind (run row27136Orientation.signs 5 0x81438491a17491747143))).map Grid.toRows)
private def box27136_13_gram45_run0 : Option (Grid 12) := box27136_13_gram45_run0Rows.map Grid.ofRows
private theorem box27136_13_gram45_run0_eq : (box27136_13_gram43_right.bind (run row27136Orientation.signs 5 0x81438491a17491747143)) = box27136_13_gram45_run0 := by decide +kernel

private theorem box27136_13_gram45_run : box27136_13_gram43_right.bind (run row27136Orientation.signs 5 0x81438491a17491747143) = box27136_13_gram45_run0 :=
  box27136_13_gram45_run0_eq

private def box27136_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram45_run0 0 0 3 7 (125861755979242) false).map Grid.toRows)
private def box27136_13_gram45_left : Option (Grid 12) := box27136_13_gram45_leftRows.map Grid.ofRows
private theorem box27136_13_gram45_left_eq : splitChild? row27136Orientation.signs box27136_13_gram45_run0 0 0 3 7 (125861755979242) false = box27136_13_gram45_left := by decide +kernel

private def box27136_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram45_run0 0 0 3 7 (125861755979242) true).map Grid.toRows)
private def box27136_13_gram45_right : Option (Grid 12) := box27136_13_gram45_rightRows.map Grid.ofRows
private theorem box27136_13_gram45_right_eq : splitChild? row27136Orientation.signs box27136_13_gram45_run0 0 0 3 7 (125861755979242) true = box27136_13_gram45_right := by decide +kernel

private def box27136_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram45_left.bind (run row27136Orientation.signs 20 0x8491927661b5814376928491b498b198b9a3b0a3b073ba53ba51b0518041b198b7839783b9738473))).map Grid.toRows)
private def box27136_13_gram46_run0 : Option (Grid 12) := box27136_13_gram46_run0Rows.map Grid.ofRows
private theorem box27136_13_gram46_run0_eq : (box27136_13_gram45_left.bind (run row27136Orientation.signs 20 0x8491927661b5814376928491b498b198b9a3b0a3b073ba53ba51b0518041b198b7839783b9738473)) = box27136_13_gram46_run0 := by decide +kernel

private theorem box27136_13_gram46_run : box27136_13_gram45_left.bind (run row27136Orientation.signs 20 0x8491927661b5814376928491b498b198b9a3b0a3b073ba53ba51b0518041b198b7839783b9738473) = box27136_13_gram46_run0 :=
  box27136_13_gram46_run0_eq

private def box27136_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram46_run0 0 0 4 7 (-72242967802958) false).map Grid.toRows)
private def box27136_13_gram46_left : Option (Grid 12) := box27136_13_gram46_leftRows.map Grid.ofRows
private theorem box27136_13_gram46_left_eq : splitChild? row27136Orientation.signs box27136_13_gram46_run0 0 0 4 7 (-72242967802958) false = box27136_13_gram46_left := by decide +kernel

private def box27136_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram46_run0 0 0 4 7 (-72242967802958) true).map Grid.toRows)
private def box27136_13_gram46_right : Option (Grid 12) := box27136_13_gram46_rightRows.map Grid.ofRows
private theorem box27136_13_gram46_right_eq : splitChild? row27136Orientation.signs box27136_13_gram46_run0 0 0 4 7 (-72242967802958) true = box27136_13_gram46_right := by decide +kernel

private def box27136_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram46_left.bind (run row27136Orientation.signs 32 0x9761762161b021b0b160b2a9b0a960a992a7a6976197b2969276b1a571a4b084a274a2b36072ba51a0414231762161b021b0b9a076a9b0a9b498b398b198b4a792a742a7ba97a6976197b2969276a1b5b1a56094b784b084a274a6b3a2b3b783ba538143849192717621b9a0b4a0219064a963a961a9b398b198ba97a6976197b2969276b784b0846174a6b3ba538143769284919271a341b9a0b4a021904280b74063a9b0a9b498a6979276b084a974a174a074a6b397838273817380437692607284919271b4a02190327063a9b498a6977194709493749174a0749074847342738173b07371437043))).map Grid.toRows)
private def box27136_13_gram47_run0 : Option (Grid 12) := box27136_13_gram47_run0Rows.map Grid.ofRows
private theorem box27136_13_gram47_run0_eq : (box27136_13_gram46_left.bind (run row27136Orientation.signs 32 0x9761762161b021b0b160b2a9b0a960a992a7a6976197b2969276b1a571a4b084a274a2b36072ba51a0414231762161b021b0b9a076a9b0a9b498b398b198b4a792a742a7ba97a6976197b2969276a1b5b1a56094b784b084a274a6b3a2b3b783ba538143849192717621b9a0b4a0219064a963a961a9b398b198ba97a6976197b2969276b784b0846174a6b3ba538143769284919271a341b9a0b4a021904280b74063a9b0a9b498a6979276b084a974a174a074a6b397838273817380437692607284919271b4a02190327063a9b498a6977194709493749174a0749074847342738173b07371437043)) = box27136_13_gram47_run0 := by decide +kernel

private def box27136_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram47_run0.bind (run row27136Orientation.signs 32 0x9761762161b021b0b160b2a9b0a960a992a7a6976197b2969276b1a571a4b084a274a2b36072ba51a0414231762161b021b0b9a076a9b0a9b498b398b198b4a792a742a7ba97a6976197b2969276a1b5b1a56094b784b084a274a6b3a2b3b783ba538143849192717621b9a0b4a0219064a963a961a9b398b198ba97a6976197b2969276b784b0846174a6b3ba538143769284919271a341b9a0b4a021904280b74063a9b0a9b498a697))).map Grid.toRows)
private def box27136_13_gram47_run32 : Option (Grid 12) := box27136_13_gram47_run32Rows.map Grid.ofRows
private theorem box27136_13_gram47_run32_eq : (box27136_13_gram47_run0.bind (run row27136Orientation.signs 32 0x9761762161b021b0b160b2a9b0a960a992a7a6976197b2969276b1a571a4b084a274a2b36072ba51a0414231762161b021b0b9a076a9b0a9b498b398b198b4a792a742a7ba97a6976197b2969276a1b5b1a56094b784b084a274a6b3a2b3b783ba538143849192717621b9a0b4a0219064a963a961a9b398b198ba97a6976197b2969276b784b0846174a6b3ba538143769284919271a341b9a0b4a021904280b74063a9b0a9b498a697)) = box27136_13_gram47_run32 := by decide +kernel

private def box27136_13_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram47_run32.bind (run row27136Orientation.signs 32 0x9761762161b021b0b160b2a9b0a960a992a7a6976197b2969276b1a571a4b084a274a2b36072ba51a0414231762161b021b0b9a076a9b0a9b498b398b198b4a792a742a7ba97a6976197b2969276a1b5b1a56094b784b084a274a6b3a2b3b783ba538143849192717621))).map Grid.toRows)
private def box27136_13_gram47_run64 : Option (Grid 12) := box27136_13_gram47_run64Rows.map Grid.ofRows
private theorem box27136_13_gram47_run64_eq : (box27136_13_gram47_run32.bind (run row27136Orientation.signs 32 0x9761762161b021b0b160b2a9b0a960a992a7a6976197b2969276b1a571a4b084a274a2b36072ba51a0414231762161b021b0b9a076a9b0a9b498b398b198b4a792a742a7ba97a6976197b2969276a1b5b1a56094b784b084a274a6b3a2b3b783ba538143849192717621)) = box27136_13_gram47_run64 := by decide +kernel

private def box27136_13_gram47_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram47_run64.bind (run row27136Orientation.signs 21 0x9761762161b021b0b160b2a9b0a960a992a7a6976197b2969276b1a571a4b084a274a2b36072ba51a041))).map Grid.toRows)
private def box27136_13_gram47_run96 : Option (Grid 12) := box27136_13_gram47_run96Rows.map Grid.ofRows
private theorem box27136_13_gram47_run96_eq : (box27136_13_gram47_run64.bind (run row27136Orientation.signs 21 0x9761762161b021b0b160b2a9b0a960a992a7a6976197b2969276b1a571a4b084a274a2b36072ba51a041)) = box27136_13_gram47_run96 := by decide +kernel

private theorem box27136_13_gram47_run : box27136_13_gram46_left.bind (run row27136Orientation.signs 117 0x9761762161b021b0b160b2a9b0a960a992a7a6976197b2969276b1a571a4b084a274a2b36072ba51a0414231762161b021b0b9a076a9b0a9b498b398b198b4a792a742a7ba97a6976197b2969276a1b5b1a56094b784b084a274a6b3a2b3b783ba538143849192717621b9a0b4a0219064a963a961a9b398b198ba97a6976197b2969276b784b0846174a6b3ba538143769284919271a341b9a0b4a021904280b74063a9b0a9b498a6979276b084a974a174a074a6b397838273817380437692607284919271b4a02190327063a9b498a6977194709493749174a0749074847342738173b07371437043) = box27136_13_gram47_run96 :=
  run_from_eq row27136Orientation.signs 32 85 0x9761762161b021b0b160b2a9b0a960a992a7a6976197b2969276b1a571a4b084a274a2b36072ba51a0414231762161b021b0b9a076a9b0a9b498b398b198b4a792a742a7ba97a6976197b2969276a1b5b1a56094b784b084a274a6b3a2b3b783ba538143849192717621b9a0b4a0219064a963a961a9b398b198ba97a6976197b2969276b784b0846174a6b3ba538143769284919271a341b9a0b4a021904280b74063a9b0a9b498a6979276b084a974a174a074a6b397838273817380437692607284919271b4a02190327063a9b498a6977194709493749174a0749074847342738173b07371437043 box27136_13_gram47_run0_eq (run_from_eq row27136Orientation.signs 32 53 0x9761762161b021b0b160b2a9b0a960a992a7a6976197b2969276b1a571a4b084a274a2b36072ba51a0414231762161b021b0b9a076a9b0a9b498b398b198b4a792a742a7ba97a6976197b2969276a1b5b1a56094b784b084a274a6b3a2b3b783ba538143849192717621b9a0b4a0219064a963a961a9b398b198ba97a6976197b2969276b784b0846174a6b3ba538143769284919271a341b9a0b4a021904280b74063a9b0a9b498a697 box27136_13_gram47_run32_eq (run_from_eq row27136Orientation.signs 32 21 0x9761762161b021b0b160b2a9b0a960a992a7a6976197b2969276b1a571a4b084a274a2b36072ba51a0414231762161b021b0b9a076a9b0a9b498b398b198b4a792a742a7ba97a6976197b2969276a1b5b1a56094b784b084a274a6b3a2b3b783ba538143849192717621 box27136_13_gram47_run64_eq (box27136_13_gram47_run96_eq)))

def box27136_13_gram47 : Tree 12 := .close 117 0x9761762161b021b0b160b2a9b0a960a992a7a6976197b2969276b1a571a4b084a274a2b36072ba51a0414231762161b021b0b9a076a9b0a9b498b398b198b4a792a742a7ba97a6976197b2969276a1b5b1a56094b784b084a274a6b3a2b3b783ba538143849192717621b9a0b4a0219064a963a961a9b398b198ba97a6976197b2969276b784b0846174a6b3ba538143769284919271a341b9a0b4a021904280b74063a9b0a9b498a6979276b084a974a174a074a6b397838273817380437692607284919271b4a02190327063a9b498a6977194709493749174a0749074847342738173b07371437043
private theorem box27136_13_gram47_checked : box27136_13_gram47.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram47_run (by decide +kernel)

private def box27136_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram46_right.bind (run row27136Orientation.signs 32 0x92bab2a9a2b8b9a8ba98ba97b2969276b784a974a874a2748473769297819281847182714271ba514231b9a0b7a0b4a021808270a840b0a9b198b1a571a4a974a1749174a0748173807371437043))).map Grid.toRows)
private def box27136_13_gram48_run0 : Option (Grid 12) := box27136_13_gram48_run0Rows.map Grid.ofRows
private theorem box27136_13_gram48_run0_eq : (box27136_13_gram46_right.bind (run row27136Orientation.signs 32 0x92bab2a9a2b8b9a8ba98ba97b2969276b784a974a874a2748473769297819281847182714271ba514231b9a0b7a0b4a021808270a840b0a9b198b1a571a4a974a1749174a0748173807371437043)) = box27136_13_gram48_run0 := by decide +kernel

private def box27136_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram48_run0.bind (run row27136Orientation.signs 7 0x92bab2a9a2b8b9a8ba98ba97b296))).map Grid.toRows)
private def box27136_13_gram48_run32 : Option (Grid 12) := box27136_13_gram48_run32Rows.map Grid.ofRows
private theorem box27136_13_gram48_run32_eq : (box27136_13_gram48_run0.bind (run row27136Orientation.signs 7 0x92bab2a9a2b8b9a8ba98ba97b296)) = box27136_13_gram48_run32 := by decide +kernel

private theorem box27136_13_gram48_run : box27136_13_gram46_right.bind (run row27136Orientation.signs 39 0x92bab2a9a2b8b9a8ba98ba97b2969276b784a974a874a2748473769297819281847182714271ba514231b9a0b7a0b4a021808270a840b0a9b198b1a571a4a974a1749174a0748173807371437043) = box27136_13_gram48_run32 :=
  run_from_eq row27136Orientation.signs 32 7 0x92bab2a9a2b8b9a8ba98ba97b2969276b784a974a874a2748473769297819281847182714271ba514231b9a0b7a0b4a021808270a840b0a9b198b1a571a4a974a1749174a0748173807371437043 box27136_13_gram48_run0_eq (box27136_13_gram48_run32_eq)

def box27136_13_gram48 : Tree 12 := .close 39 0x92bab2a9a2b8b9a8ba98ba97b2969276b784a974a874a2748473769297819281847182714271ba514231b9a0b7a0b4a021808270a840b0a9b198b1a571a4a974a1749174a0748173807371437043
private theorem box27136_13_gram48_checked : box27136_13_gram48.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram48_run (by decide +kernel)

def box27136_13_gram46 : Tree 12 := .split 20 0x8491927661b5814376928491b498b198b9a3b0a3b073ba53ba51b0518041b198b7839783b9738473 4 7 (-72242967802958) box27136_13_gram47 box27136_13_gram48
private theorem box27136_13_gram46_checked : box27136_13_gram46.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram45_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram46_run box27136_13_gram46_left_eq box27136_13_gram46_right_eq box27136_13_gram47_checked box27136_13_gram48_checked

private def box27136_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram45_right.bind (run row27136Orientation.signs 30 0x706276a960a9a697a690762060a9a697a6b3ba53769260729271ba5163a9b198a6979783b9732190a974a37493749174a07490749783817371437043))).map Grid.toRows)
private def box27136_13_gram49_run0 : Option (Grid 12) := box27136_13_gram49_run0Rows.map Grid.ofRows
private theorem box27136_13_gram49_run0_eq : (box27136_13_gram45_right.bind (run row27136Orientation.signs 30 0x706276a960a9a697a690762060a9a697a6b3ba53769260729271ba5163a9b198a6979783b9732190a974a37493749174a07490749783817371437043)) = box27136_13_gram49_run0 := by decide +kernel

private theorem box27136_13_gram49_run : box27136_13_gram45_right.bind (run row27136Orientation.signs 30 0x706276a960a9a697a690762060a9a697a6b3ba53769260729271ba5163a9b198a6979783b9732190a974a37493749174a07490749783817371437043) = box27136_13_gram49_run0 :=
  box27136_13_gram49_run0_eq

def box27136_13_gram49 : Tree 12 := .close 30 0x706276a960a9a697a690762060a9a697a6b3ba53769260729271ba5163a9b198a6979783b9732190a974a37493749174a07490749783817371437043
private theorem box27136_13_gram49_checked : box27136_13_gram49.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram49_run (by decide +kernel)

def box27136_13_gram45 : Tree 12 := .split 5 0x81438491a17491747143 3 7 (125861755979242) box27136_13_gram46 box27136_13_gram49
private theorem box27136_13_gram45_checked : box27136_13_gram45.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram43_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram45_run box27136_13_gram45_left_eq box27136_13_gram45_right_eq box27136_13_gram46_checked box27136_13_gram49_checked

def box27136_13_gram43 : Tree 12 := .split 1 0x8473 4 7 (-75670712087622) box27136_13_gram44 box27136_13_gram45
private theorem box27136_13_gram43_checked : box27136_13_gram43.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram42_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram43_run box27136_13_gram43_left_eq box27136_13_gram43_right_eq box27136_13_gram44_checked box27136_13_gram45_checked

private def box27136_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram42_right.bind (run row27136Orientation.signs 19 0x92b6b296b9a3b2a3ba53927121909270327097409140a297a974a37493749074974371437043))).map Grid.toRows)
private def box27136_13_gram50_run0 : Option (Grid 12) := box27136_13_gram50_run0Rows.map Grid.ofRows
private theorem box27136_13_gram50_run0_eq : (box27136_13_gram42_right.bind (run row27136Orientation.signs 19 0x92b6b296b9a3b2a3ba53927121909270327097409140a297a974a37493749074974371437043)) = box27136_13_gram50_run0 := by decide +kernel

private theorem box27136_13_gram50_run : box27136_13_gram42_right.bind (run row27136Orientation.signs 19 0x92b6b296b9a3b2a3ba53927121909270327097409140a297a974a37493749074974371437043) = box27136_13_gram50_run0 :=
  box27136_13_gram50_run0_eq

def box27136_13_gram50 : Tree 12 := .close 19 0x92b6b296b9a3b2a3ba53927121909270327097409140a297a974a37493749074974371437043
private theorem box27136_13_gram50_checked : box27136_13_gram50.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram50_run (by decide +kernel)

def box27136_13_gram42 : Tree 12 := .split 12 0x639490436497b1a57194a0947094a9749374a17471437043 3 7 (131401637969664) box27136_13_gram43 box27136_13_gram50
theorem box27136_13_gram42_checked : box27136_13_gram42.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram41_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram42_run box27136_13_gram42_left_eq box27136_13_gram42_right_eq box27136_13_gram43_checked box27136_13_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
