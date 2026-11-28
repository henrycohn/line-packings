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
private def box27136_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram43_left.bind (run row27136Orientation.signs 3 0xa1947194a974))).map Grid.toRows)
private def box27136_14_gram44_run0 : Option (Grid 12) := box27136_14_gram44_run0Rows.map Grid.ofRows
private theorem box27136_14_gram44_run0_eq : (box27136_14_gram43_left.bind (run row27136Orientation.signs 3 0xa1947194a974)) = box27136_14_gram44_run0 := by decide +kernel

private theorem box27136_14_gram44_run : box27136_14_gram43_left.bind (run row27136Orientation.signs 3 0xa1947194a974) = box27136_14_gram44_run0 :=
  box27136_14_gram44_run0_eq

private def box27136_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram44_run0 0 0 3 7 (143099958150569) false).map Grid.toRows)
private def box27136_14_gram44_left : Option (Grid 12) := box27136_14_gram44_leftRows.map Grid.ofRows
private theorem box27136_14_gram44_left_eq : splitChild? row27136Orientation.signs box27136_14_gram44_run0 0 0 3 7 (143099958150569) false = box27136_14_gram44_left := by decide +kernel

private def box27136_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram44_run0 0 0 3 7 (143099958150569) true).map Grid.toRows)
private def box27136_14_gram44_right : Option (Grid 12) := box27136_14_gram44_rightRows.map Grid.ofRows
private theorem box27136_14_gram44_right_eq : splitChild? row27136Orientation.signs box27136_14_gram44_run0 0 0 3 7 (143099958150569) true = box27136_14_gram44_right := by decide +kernel

private theorem box27136_14_gram45_run : box27136_14_gram44_left.bind (run row27136Orientation.signs 0 0x0) = box27136_14_gram44_left :=
  run_from_zero row27136Orientation.signs 0 box27136_14_gram44_left

private def box27136_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram44_left 0 0 4 7 (-69025433629682) false).map Grid.toRows)
private def box27136_14_gram45_left : Option (Grid 12) := box27136_14_gram45_leftRows.map Grid.ofRows
private theorem box27136_14_gram45_left_eq : splitChild? row27136Orientation.signs box27136_14_gram44_left 0 0 4 7 (-69025433629682) false = box27136_14_gram45_left := by decide +kernel

private def box27136_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram44_left 0 0 4 7 (-69025433629682) true).map Grid.toRows)
private def box27136_14_gram45_right : Option (Grid 12) := box27136_14_gram45_rightRows.map Grid.ofRows
private theorem box27136_14_gram45_right_eq : splitChild? row27136Orientation.signs box27136_14_gram44_left 0 0 4 7 (-69025433629682) true = box27136_14_gram45_right := by decide +kernel

private def box27136_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram45_left.bind (run row27136Orientation.signs 8 0x904363947194a0947094a97493747043))).map Grid.toRows)
private def box27136_14_gram46_run0 : Option (Grid 12) := box27136_14_gram46_run0Rows.map Grid.ofRows
private theorem box27136_14_gram46_run0_eq : (box27136_14_gram45_left.bind (run row27136Orientation.signs 8 0x904363947194a0947094a97493747043)) = box27136_14_gram46_run0 := by decide +kernel

private theorem box27136_14_gram46_run : box27136_14_gram45_left.bind (run row27136Orientation.signs 8 0x904363947194a0947094a97493747043) = box27136_14_gram46_run0 :=
  box27136_14_gram46_run0_eq

private def box27136_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram46_run0 0 0 3 7 (132061714218579) false).map Grid.toRows)
private def box27136_14_gram46_left : Option (Grid 12) := box27136_14_gram46_leftRows.map Grid.ofRows
private theorem box27136_14_gram46_left_eq : splitChild? row27136Orientation.signs box27136_14_gram46_run0 0 0 3 7 (132061714218579) false = box27136_14_gram46_left := by decide +kernel

private def box27136_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram46_run0 0 0 3 7 (132061714218579) true).map Grid.toRows)
private def box27136_14_gram46_right : Option (Grid 12) := box27136_14_gram46_rightRows.map Grid.ofRows
private theorem box27136_14_gram46_right_eq : splitChild? row27136Orientation.signs box27136_14_gram46_run0 0 0 3 7 (132061714218579) true = box27136_14_gram46_right := by decide +kernel

private theorem box27136_14_gram47_run : box27136_14_gram46_left.bind (run row27136Orientation.signs 0 0x0) = box27136_14_gram46_left :=
  run_from_zero row27136Orientation.signs 0 box27136_14_gram46_left

private def box27136_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram46_left 0 0 4 7 (-75733278858177) false).map Grid.toRows)
private def box27136_14_gram47_left : Option (Grid 12) := box27136_14_gram47_leftRows.map Grid.ofRows
private theorem box27136_14_gram47_left_eq : splitChild? row27136Orientation.signs box27136_14_gram46_left 0 0 4 7 (-75733278858177) false = box27136_14_gram47_left := by decide +kernel

private def box27136_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram46_left 0 0 4 7 (-75733278858177) true).map Grid.toRows)
private def box27136_14_gram47_right : Option (Grid 12) := box27136_14_gram47_rightRows.map Grid.ofRows
private theorem box27136_14_gram47_right_eq : splitChild? row27136Orientation.signs box27136_14_gram46_left 0 0 4 7 (-75733278858177) true = box27136_14_gram47_right := by decide +kernel

private def box27136_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram47_left.bind (run row27136Orientation.signs 32 0x613063ba61a960a9a697a6b3ba536072ba516140762063a960a9b198a6976497a974a174a074b9a397838143769260728491927121909270974071947094a974a3749374917490748473817371437043))).map Grid.toRows)
private def box27136_14_gram48_run0 : Option (Grid 12) := box27136_14_gram48_run0Rows.map Grid.ofRows
private theorem box27136_14_gram48_run0_eq : (box27136_14_gram47_left.bind (run row27136Orientation.signs 32 0x613063ba61a960a9a697a6b3ba536072ba516140762063a960a9b198a6976497a974a174a074b9a397838143769260728491927121909270974071947094a974a3749374917490748473817371437043)) = box27136_14_gram48_run0 := by decide +kernel

private def box27136_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram48_run0.bind (run row27136Orientation.signs 8 0x613063ba61a960a9a697a6b3ba536072))).map Grid.toRows)
private def box27136_14_gram48_run32 : Option (Grid 12) := box27136_14_gram48_run32Rows.map Grid.ofRows
private theorem box27136_14_gram48_run32_eq : (box27136_14_gram48_run0.bind (run row27136Orientation.signs 8 0x613063ba61a960a9a697a6b3ba536072)) = box27136_14_gram48_run32 := by decide +kernel

private theorem box27136_14_gram48_run : box27136_14_gram47_left.bind (run row27136Orientation.signs 40 0x613063ba61a960a9a697a6b3ba536072ba516140762063a960a9b198a6976497a974a174a074b9a397838143769260728491927121909270974071947094a974a3749374917490748473817371437043) = box27136_14_gram48_run32 :=
  run_from_eq row27136Orientation.signs 32 8 0x613063ba61a960a9a697a6b3ba536072ba516140762063a960a9b198a6976497a974a174a074b9a397838143769260728491927121909270974071947094a974a3749374917490748473817371437043 box27136_14_gram48_run0_eq (box27136_14_gram48_run32_eq)

def box27136_14_gram48 : Tree 12 := .close 40 0x613063ba61a960a9a697a6b3ba536072ba516140762063a960a9b198a6976497a974a174a074b9a397838143769260728491927121909270974071947094a974a3749374917490748473817371437043
private theorem box27136_14_gram48_checked : box27136_14_gram48.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram48_run (by decide +kernel)

private def box27136_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram47_right.bind (run row27136Orientation.signs 3 0xa174a0747143))).map Grid.toRows)
private def box27136_14_gram49_run0 : Option (Grid 12) := box27136_14_gram49_run0Rows.map Grid.ofRows
private theorem box27136_14_gram49_run0_eq : (box27136_14_gram47_right.bind (run row27136Orientation.signs 3 0xa174a0747143)) = box27136_14_gram49_run0 := by decide +kernel

private theorem box27136_14_gram49_run : box27136_14_gram47_right.bind (run row27136Orientation.signs 3 0xa174a0747143) = box27136_14_gram49_run0 :=
  box27136_14_gram49_run0_eq

private def box27136_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram49_run0 0 0 3 7 (126542592252584) false).map Grid.toRows)
private def box27136_14_gram49_left : Option (Grid 12) := box27136_14_gram49_leftRows.map Grid.ofRows
private theorem box27136_14_gram49_left_eq : splitChild? row27136Orientation.signs box27136_14_gram49_run0 0 0 3 7 (126542592252584) false = box27136_14_gram49_left := by decide +kernel

private def box27136_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram49_run0 0 0 3 7 (126542592252584) true).map Grid.toRows)
private def box27136_14_gram49_right : Option (Grid 12) := box27136_14_gram49_rightRows.map Grid.ofRows
private theorem box27136_14_gram49_right_eq : splitChild? row27136Orientation.signs box27136_14_gram49_run0 0 0 3 7 (126542592252584) true = box27136_14_gram49_right := by decide +kernel

private def box27136_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram49_left.bind (run row27136Orientation.signs 25 0xb498849181438491b4a0b4a9b9a3b0a3ba5381438491ba51b198b1a5b073814380438491b051b1989174b7839783b9738473))).map Grid.toRows)
private def box27136_14_gram50_run0 : Option (Grid 12) := box27136_14_gram50_run0Rows.map Grid.ofRows
private theorem box27136_14_gram50_run0_eq : (box27136_14_gram49_left.bind (run row27136Orientation.signs 25 0xb498849181438491b4a0b4a9b9a3b0a3ba5381438491ba51b198b1a5b073814380438491b051b1989174b7839783b9738473)) = box27136_14_gram50_run0 := by decide +kernel

private theorem box27136_14_gram50_run : box27136_14_gram49_left.bind (run row27136Orientation.signs 25 0xb498849181438491b4a0b4a9b9a3b0a3ba5381438491ba51b198b1a5b073814380438491b051b1989174b7839783b9738473) = box27136_14_gram50_run0 :=
  box27136_14_gram50_run0_eq

private def box27136_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram50_run0 0 0 4 7 (-72379356243930) false).map Grid.toRows)
private def box27136_14_gram50_left : Option (Grid 12) := box27136_14_gram50_leftRows.map Grid.ofRows
private theorem box27136_14_gram50_left_eq : splitChild? row27136Orientation.signs box27136_14_gram50_run0 0 0 4 7 (-72379356243930) false = box27136_14_gram50_left := by decide +kernel

private def box27136_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram50_run0 0 0 4 7 (-72379356243930) true).map Grid.toRows)
private def box27136_14_gram50_right : Option (Grid 12) := box27136_14_gram50_rightRows.map Grid.ofRows
private theorem box27136_14_gram50_right_eq : splitChild? row27136Orientation.signs box27136_14_gram50_run0 0 0 4 7 (-72379356243930) true = box27136_14_gram50_right := by decide +kernel

private def box27136_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram50_left.bind (run row27136Orientation.signs 31 0xa1b5ba74b4a0ba97b784b084ba538491a341b9a0b4a0b740b0a9b498b198b084a974a174a074978381738043849171947094a37493749174847381737143))).map Grid.toRows)
private def box27136_14_gram51_run0 : Option (Grid 12) := box27136_14_gram51_run0Rows.map Grid.ofRows
private theorem box27136_14_gram51_run0_eq : (box27136_14_gram50_left.bind (run row27136Orientation.signs 31 0xa1b5ba74b4a0ba97b784b084ba538491a341b9a0b4a0b740b0a9b498b198b084a974a174a074978381738043849171947094a37493749174847381737143)) = box27136_14_gram51_run0 := by decide +kernel

private theorem box27136_14_gram51_run : box27136_14_gram50_left.bind (run row27136Orientation.signs 31 0xa1b5ba74b4a0ba97b784b084ba538491a341b9a0b4a0b740b0a9b498b198b084a974a174a074978381738043849171947094a37493749174847381737143) = box27136_14_gram51_run0 :=
  box27136_14_gram51_run0_eq

def box27136_14_gram51 : Tree 12 := .close 31 0xa1b5ba74b4a0ba97b784b084ba538491a341b9a0b4a0b740b0a9b498b198b084a974a174a074978381738043849171947094a37493749174847381737143
private theorem box27136_14_gram51_checked : box27136_14_gram51.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram51_run (by decide +kernel)

private def box27136_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram50_right.bind (run row27136Orientation.signs 22 0xb1a5ba74b4a0b498ba97b784b084b7819781b9a0b4a0b7408430b0a9b198a974a174a0748173807371437043))).map Grid.toRows)
private def box27136_14_gram52_run0 : Option (Grid 12) := box27136_14_gram52_run0Rows.map Grid.ofRows
private theorem box27136_14_gram52_run0_eq : (box27136_14_gram50_right.bind (run row27136Orientation.signs 22 0xb1a5ba74b4a0b498ba97b784b084b7819781b9a0b4a0b7408430b0a9b198a974a174a0748173807371437043)) = box27136_14_gram52_run0 := by decide +kernel

private theorem box27136_14_gram52_run : box27136_14_gram50_right.bind (run row27136Orientation.signs 22 0xb1a5ba74b4a0b498ba97b784b084b7819781b9a0b4a0b7408430b0a9b198a974a174a0748173807371437043) = box27136_14_gram52_run0 :=
  box27136_14_gram52_run0_eq

def box27136_14_gram52 : Tree 12 := .close 22 0xb1a5ba74b4a0b498ba97b784b084b7819781b9a0b4a0b7408430b0a9b198a974a174a0748173807371437043
private theorem box27136_14_gram52_checked : box27136_14_gram52.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram52_run (by decide +kernel)

def box27136_14_gram50 : Tree 12 := .split 25 0xb498849181438491b4a0b4a9b9a3b0a3ba5381438491ba51b198b1a5b073814380438491b051b1989174b7839783b9738473 4 7 (-72379356243930) box27136_14_gram51 box27136_14_gram52
private theorem box27136_14_gram50_checked : box27136_14_gram50.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram50_run box27136_14_gram50_left_eq box27136_14_gram50_right_eq box27136_14_gram51_checked box27136_14_gram52_checked

private def box27136_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram49_right.bind (run row27136Orientation.signs 28 0x706276a960a9a697a6b3ba53ba51762063a960a9b198a697b1a5a9749783b9737692607292712190a37493749174a0749074817371437043))).map Grid.toRows)
private def box27136_14_gram53_run0 : Option (Grid 12) := box27136_14_gram53_run0Rows.map Grid.ofRows
private theorem box27136_14_gram53_run0_eq : (box27136_14_gram49_right.bind (run row27136Orientation.signs 28 0x706276a960a9a697a6b3ba53ba51762063a960a9b198a697b1a5a9749783b9737692607292712190a37493749174a0749074817371437043)) = box27136_14_gram53_run0 := by decide +kernel

private theorem box27136_14_gram53_run : box27136_14_gram49_right.bind (run row27136Orientation.signs 28 0x706276a960a9a697a6b3ba53ba51762063a960a9b198a697b1a5a9749783b9737692607292712190a37493749174a0749074817371437043) = box27136_14_gram53_run0 :=
  box27136_14_gram53_run0_eq

def box27136_14_gram53 : Tree 12 := .close 28 0x706276a960a9a697a6b3ba53ba51762063a960a9b198a697b1a5a9749783b9737692607292712190a37493749174a0749074817371437043
private theorem box27136_14_gram53_checked : box27136_14_gram53.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram49_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram53_run (by decide +kernel)

def box27136_14_gram49 : Tree 12 := .split 3 0xa174a0747143 3 7 (126542592252584) box27136_14_gram50 box27136_14_gram53
private theorem box27136_14_gram49_checked : box27136_14_gram49.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram47_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram49_run box27136_14_gram49_left_eq box27136_14_gram49_right_eq box27136_14_gram50_checked box27136_14_gram53_checked

def box27136_14_gram47 : Tree 12 := .split 0 0x0 4 7 (-75733278858177) box27136_14_gram48 box27136_14_gram49
private theorem box27136_14_gram47_checked : box27136_14_gram47.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram46_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram47_run box27136_14_gram47_left_eq box27136_14_gram47_right_eq box27136_14_gram48_checked box27136_14_gram49_checked

private def box27136_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram46_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_14_gram54_run0 : Option (Grid 12) := box27136_14_gram54_run0Rows.map Grid.ofRows
private theorem box27136_14_gram54_run0_eq : (box27136_14_gram46_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_14_gram54_run0 := by decide +kernel

private theorem box27136_14_gram54_run : box27136_14_gram46_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_14_gram54_run0 :=
  box27136_14_gram54_run0_eq

def box27136_14_gram54 : Tree 12 := .close 1 0x7043
private theorem box27136_14_gram54_checked : box27136_14_gram54.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram54_run (by decide +kernel)

def box27136_14_gram46 : Tree 12 := .split 8 0x904363947194a0947094a97493747043 3 7 (132061714218579) box27136_14_gram47 box27136_14_gram54
private theorem box27136_14_gram46_checked : box27136_14_gram46.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram45_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram46_run box27136_14_gram46_left_eq box27136_14_gram46_right_eq box27136_14_gram47_checked box27136_14_gram54_checked

private def box27136_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram45_right.bind (run row27136Orientation.signs 2 0xa194a974))).map Grid.toRows)
private def box27136_14_gram55_run0 : Option (Grid 12) := box27136_14_gram55_run0Rows.map Grid.ofRows
private theorem box27136_14_gram55_run0_eq : (box27136_14_gram45_right.bind (run row27136Orientation.signs 2 0xa194a974)) = box27136_14_gram55_run0 := by decide +kernel

private theorem box27136_14_gram55_run : box27136_14_gram45_right.bind (run row27136Orientation.signs 2 0xa194a974) = box27136_14_gram55_run0 :=
  box27136_14_gram55_run0_eq

private def box27136_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram55_run0 0 0 3 7 (132061714218579) false).map Grid.toRows)
private def box27136_14_gram55_left : Option (Grid 12) := box27136_14_gram55_leftRows.map Grid.ofRows
private theorem box27136_14_gram55_left_eq : splitChild? row27136Orientation.signs box27136_14_gram55_run0 0 0 3 7 (132061714218579) false = box27136_14_gram55_left := by decide +kernel

private def box27136_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram55_run0 0 0 3 7 (132061714218579) true).map Grid.toRows)
private def box27136_14_gram55_right : Option (Grid 12) := box27136_14_gram55_rightRows.map Grid.ofRows
private theorem box27136_14_gram55_right_eq : splitChild? row27136Orientation.signs box27136_14_gram55_run0 0 0 3 7 (132061714218579) true = box27136_14_gram55_right := by decide +kernel

private def box27136_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram55_left.bind (run row27136Orientation.signs 3 0x827380438473))).map Grid.toRows)
private def box27136_14_gram56_run0 : Option (Grid 12) := box27136_14_gram56_run0Rows.map Grid.ofRows
private theorem box27136_14_gram56_run0_eq : (box27136_14_gram55_left.bind (run row27136Orientation.signs 3 0x827380438473)) = box27136_14_gram56_run0 := by decide +kernel

private theorem box27136_14_gram56_run : box27136_14_gram55_left.bind (run row27136Orientation.signs 3 0x827380438473) = box27136_14_gram56_run0 :=
  box27136_14_gram56_run0_eq

private def box27136_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram56_run0 0 0 4 7 (-62317588401187) false).map Grid.toRows)
private def box27136_14_gram56_left : Option (Grid 12) := box27136_14_gram56_leftRows.map Grid.ofRows
private theorem box27136_14_gram56_left_eq : splitChild? row27136Orientation.signs box27136_14_gram56_run0 0 0 4 7 (-62317588401187) false = box27136_14_gram56_left := by decide +kernel

private def box27136_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram56_run0 0 0 4 7 (-62317588401187) true).map Grid.toRows)
private def box27136_14_gram56_right : Option (Grid 12) := box27136_14_gram56_rightRows.map Grid.ofRows
private theorem box27136_14_gram56_right_eq : splitChild? row27136Orientation.signs box27136_14_gram56_run0 0 0 4 7 (-62317588401187) true = box27136_14_gram56_right := by decide +kernel

private def box27136_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram56_left.bind (run row27136Orientation.signs 5 0xa0412180b1a593748073))).map Grid.toRows)
private def box27136_14_gram57_run0 : Option (Grid 12) := box27136_14_gram57_run0Rows.map Grid.ofRows
private theorem box27136_14_gram57_run0_eq : (box27136_14_gram56_left.bind (run row27136Orientation.signs 5 0xa0412180b1a593748073)) = box27136_14_gram57_run0 := by decide +kernel

private theorem box27136_14_gram57_run : box27136_14_gram56_left.bind (run row27136Orientation.signs 5 0xa0412180b1a593748073) = box27136_14_gram57_run0 :=
  box27136_14_gram57_run0_eq

private def box27136_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram57_run0 0 0 3 7 (126542592252584) false).map Grid.toRows)
private def box27136_14_gram57_left : Option (Grid 12) := box27136_14_gram57_leftRows.map Grid.ofRows
private theorem box27136_14_gram57_left_eq : splitChild? row27136Orientation.signs box27136_14_gram57_run0 0 0 3 7 (126542592252584) false = box27136_14_gram57_left := by decide +kernel

private def box27136_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram57_run0 0 0 3 7 (126542592252584) true).map Grid.toRows)
private def box27136_14_gram57_right : Option (Grid 12) := box27136_14_gram57_rightRows.map Grid.ofRows
private theorem box27136_14_gram57_right_eq : splitChild? row27136Orientation.signs box27136_14_gram57_run0 0 0 3 7 (126542592252584) true = box27136_14_gram57_right := by decide +kernel

private def box27136_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram57_left.bind (run row27136Orientation.signs 20 0xb1a5ba40b498b198b9a38473b073ba53ba518410b198a174a074b783b083b9738173807371437043))).map Grid.toRows)
private def box27136_14_gram58_run0 : Option (Grid 12) := box27136_14_gram58_run0Rows.map Grid.ofRows
private theorem box27136_14_gram58_run0_eq : (box27136_14_gram57_left.bind (run row27136Orientation.signs 20 0xb1a5ba40b498b198b9a38473b073ba53ba518410b198a174a074b783b083b9738173807371437043)) = box27136_14_gram58_run0 := by decide +kernel

private theorem box27136_14_gram58_run : box27136_14_gram57_left.bind (run row27136Orientation.signs 20 0xb1a5ba40b498b198b9a38473b073ba53ba518410b198a174a074b783b083b9738173807371437043) = box27136_14_gram58_run0 :=
  box27136_14_gram58_run0_eq

def box27136_14_gram58 : Tree 12 := .close 20 0xb1a5ba40b498b198b9a38473b073ba53ba518410b198a174a074b783b083b9738173807371437043
private theorem box27136_14_gram58_checked : box27136_14_gram58.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram57_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram58_run (by decide +kernel)

private def box27136_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram57_right.bind (run row27136Orientation.signs 3 0xb9739374b783))).map Grid.toRows)
private def box27136_14_gram59_run0 : Option (Grid 12) := box27136_14_gram59_run0Rows.map Grid.ofRows
private theorem box27136_14_gram59_run0_eq : (box27136_14_gram57_right.bind (run row27136Orientation.signs 3 0xb9739374b783)) = box27136_14_gram59_run0 := by decide +kernel

private theorem box27136_14_gram59_run : box27136_14_gram57_right.bind (run row27136Orientation.signs 3 0xb9739374b783) = box27136_14_gram59_run0 :=
  box27136_14_gram59_run0_eq

private def box27136_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram59_run0 0 0 4 7 (-65671511015435) false).map Grid.toRows)
private def box27136_14_gram59_left : Option (Grid 12) := box27136_14_gram59_leftRows.map Grid.ofRows
private theorem box27136_14_gram59_left_eq : splitChild? row27136Orientation.signs box27136_14_gram59_run0 0 0 4 7 (-65671511015435) false = box27136_14_gram59_left := by decide +kernel

private def box27136_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram59_run0 0 0 4 7 (-65671511015435) true).map Grid.toRows)
private def box27136_14_gram59_right : Option (Grid 12) := box27136_14_gram59_rightRows.map Grid.ofRows
private theorem box27136_14_gram59_right_eq : splitChild? row27136Orientation.signs box27136_14_gram59_run0 0 0 4 7 (-65671511015435) true = box27136_14_gram59_right := by decide +kernel

private def box27136_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram59_left.bind (run row27136Orientation.signs 32 0xb9a3b0a3ba537692ba519276b1a5ba5160a9b198a697b9a38143769284919271b05121906394a974a17450a3978381736072b1a57194a3749374a1749174a0749074847371437043))).map Grid.toRows)
private def box27136_14_gram60_run0 : Option (Grid 12) := box27136_14_gram60_run0Rows.map Grid.ofRows
private theorem box27136_14_gram60_run0_eq : (box27136_14_gram59_left.bind (run row27136Orientation.signs 32 0xb9a3b0a3ba537692ba519276b1a5ba5160a9b198a697b9a38143769284919271b05121906394a974a17450a3978381736072b1a57194a3749374a1749174a0749074847371437043)) = box27136_14_gram60_run0 := by decide +kernel

private def box27136_14_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram60_run0.bind (run row27136Orientation.signs 4 0xb9a3b0a3ba537692))).map Grid.toRows)
private def box27136_14_gram60_run32 : Option (Grid 12) := box27136_14_gram60_run32Rows.map Grid.ofRows
private theorem box27136_14_gram60_run32_eq : (box27136_14_gram60_run0.bind (run row27136Orientation.signs 4 0xb9a3b0a3ba537692)) = box27136_14_gram60_run32 := by decide +kernel

private theorem box27136_14_gram60_run : box27136_14_gram59_left.bind (run row27136Orientation.signs 36 0xb9a3b0a3ba537692ba519276b1a5ba5160a9b198a697b9a38143769284919271b05121906394a974a17450a3978381736072b1a57194a3749374a1749174a0749074847371437043) = box27136_14_gram60_run32 :=
  run_from_eq row27136Orientation.signs 32 4 0xb9a3b0a3ba537692ba519276b1a5ba5160a9b198a697b9a38143769284919271b05121906394a974a17450a3978381736072b1a57194a3749374a1749174a0749074847371437043 box27136_14_gram60_run0_eq (box27136_14_gram60_run32_eq)

private def box27136_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram60_run32 0 0 3 7 (129302153235581) false).map Grid.toRows)
private def box27136_14_gram60_left : Option (Grid 12) := box27136_14_gram60_leftRows.map Grid.ofRows
private theorem box27136_14_gram60_left_eq : splitChild? row27136Orientation.signs box27136_14_gram60_run32 0 0 3 7 (129302153235581) false = box27136_14_gram60_left := by decide +kernel

private def box27136_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram60_run32 0 0 3 7 (129302153235581) true).map Grid.toRows)
private def box27136_14_gram60_right : Option (Grid 12) := box27136_14_gram60_rightRows.map Grid.ofRows
private theorem box27136_14_gram60_right_eq : splitChild? row27136Orientation.signs box27136_14_gram60_run32 0 0 3 7 (129302153235581) true = box27136_14_gram60_right := by decide +kernel

private def box27136_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram60_left.bind (run row27136Orientation.signs 32 0xb2a8ba9882a7a297b296a296a974a874a6b384739781928184718271ba51a841b9a021806370827063a9b198a697b1a5a974a174a07497838173b073807371437043))).map Grid.toRows)
private def box27136_14_gram61_run0 : Option (Grid 12) := box27136_14_gram61_run0Rows.map Grid.ofRows
private theorem box27136_14_gram61_run0_eq : (box27136_14_gram60_left.bind (run row27136Orientation.signs 32 0xb2a8ba9882a7a297b296a296a974a874a6b384739781928184718271ba51a841b9a021806370827063a9b198a697b1a5a974a174a07497838173b073807371437043)) = box27136_14_gram61_run0 := by decide +kernel

private def box27136_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram61_run0.bind (run row27136Orientation.signs 1 0xb2a8))).map Grid.toRows)
private def box27136_14_gram61_run32 : Option (Grid 12) := box27136_14_gram61_run32Rows.map Grid.ofRows
private theorem box27136_14_gram61_run32_eq : (box27136_14_gram61_run0.bind (run row27136Orientation.signs 1 0xb2a8)) = box27136_14_gram61_run32 := by decide +kernel

private theorem box27136_14_gram61_run : box27136_14_gram60_left.bind (run row27136Orientation.signs 33 0xb2a8ba9882a7a297b296a296a974a874a6b384739781928184718271ba51a841b9a021806370827063a9b198a697b1a5a974a174a07497838173b073807371437043) = box27136_14_gram61_run32 :=
  run_from_eq row27136Orientation.signs 32 1 0xb2a8ba9882a7a297b296a296a974a874a6b384739781928184718271ba51a841b9a021806370827063a9b198a697b1a5a974a174a07497838173b073807371437043 box27136_14_gram61_run0_eq (box27136_14_gram61_run32_eq)

def box27136_14_gram61 : Tree 12 := .close 33 0xb2a8ba9882a7a297b296a296a974a874a6b384739781928184718271ba51a841b9a021806370827063a9b198a697b1a5a974a174a07497838173b073807371437043
private theorem box27136_14_gram61_checked : box27136_14_gram61.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram60_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram61_run (by decide +kernel)

private def box27136_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram60_right.bind (run row27136Orientation.signs 19 0x706276a960a9a697a974a6b3769297819271219063a9a3749374a07490749783817371437043))).map Grid.toRows)
private def box27136_14_gram62_run0 : Option (Grid 12) := box27136_14_gram62_run0Rows.map Grid.ofRows
private theorem box27136_14_gram62_run0_eq : (box27136_14_gram60_right.bind (run row27136Orientation.signs 19 0x706276a960a9a697a974a6b3769297819271219063a9a3749374a07490749783817371437043)) = box27136_14_gram62_run0 := by decide +kernel

private theorem box27136_14_gram62_run : box27136_14_gram60_right.bind (run row27136Orientation.signs 19 0x706276a960a9a697a974a6b3769297819271219063a9a3749374a07490749783817371437043) = box27136_14_gram62_run0 :=
  box27136_14_gram62_run0_eq

def box27136_14_gram62 : Tree 12 := .close 19 0x706276a960a9a697a974a6b3769297819271219063a9a3749374a07490749783817371437043
private theorem box27136_14_gram62_checked : box27136_14_gram62.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram60_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram62_run (by decide +kernel)

def box27136_14_gram60 : Tree 12 := .split 36 0xb9a3b0a3ba537692ba519276b1a5ba5160a9b198a697b9a38143769284919271b05121906394a974a17450a3978381736072b1a57194a3749374a1749174a0749074847371437043 3 7 (129302153235581) box27136_14_gram61 box27136_14_gram62
private theorem box27136_14_gram60_checked : box27136_14_gram60.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram59_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram60_run box27136_14_gram60_left_eq box27136_14_gram60_right_eq box27136_14_gram61_checked box27136_14_gram62_checked

private def box27136_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram59_right.bind (run row27136Orientation.signs 19 0xa1b5ba40b498b198b9a38473b073ba53ba518430b198a1749174a074b0838173807371437043))).map Grid.toRows)
private def box27136_14_gram63_run0 : Option (Grid 12) := box27136_14_gram63_run0Rows.map Grid.ofRows
private theorem box27136_14_gram63_run0_eq : (box27136_14_gram59_right.bind (run row27136Orientation.signs 19 0xa1b5ba40b498b198b9a38473b073ba53ba518430b198a1749174a074b0838173807371437043)) = box27136_14_gram63_run0 := by decide +kernel

private theorem box27136_14_gram63_run : box27136_14_gram59_right.bind (run row27136Orientation.signs 19 0xa1b5ba40b498b198b9a38473b073ba53ba518430b198a1749174a074b0838173807371437043) = box27136_14_gram63_run0 :=
  box27136_14_gram63_run0_eq

def box27136_14_gram63 : Tree 12 := .close 19 0xa1b5ba40b498b198b9a38473b073ba53ba518430b198a1749174a074b0838173807371437043
private theorem box27136_14_gram63_checked : box27136_14_gram63.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram63_run (by decide +kernel)

def box27136_14_gram59 : Tree 12 := .split 3 0xb9739374b783 4 7 (-65671511015435) box27136_14_gram60 box27136_14_gram63
private theorem box27136_14_gram59_checked : box27136_14_gram59.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram57_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram59_run box27136_14_gram59_left_eq box27136_14_gram59_right_eq box27136_14_gram60_checked box27136_14_gram63_checked

def box27136_14_gram57 : Tree 12 := .split 5 0xa0412180b1a593748073 3 7 (126542592252584) box27136_14_gram58 box27136_14_gram59
private theorem box27136_14_gram57_checked : box27136_14_gram57.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram56_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram57_run box27136_14_gram57_left_eq box27136_14_gram57_right_eq box27136_14_gram58_checked box27136_14_gram59_checked

private def box27136_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram56_right.bind (run row27136Orientation.signs 23 0xa1b5ba40b198b043b051b498b9a3ba53ba51b1988143a07450a3b9738473a0418430b1a59374a174807371437043))).map Grid.toRows)
private def box27136_14_gram64_run0 : Option (Grid 12) := box27136_14_gram64_run0Rows.map Grid.ofRows
private theorem box27136_14_gram64_run0_eq : (box27136_14_gram56_right.bind (run row27136Orientation.signs 23 0xa1b5ba40b198b043b051b498b9a3ba53ba51b1988143a07450a3b9738473a0418430b1a59374a174807371437043)) = box27136_14_gram64_run0 := by decide +kernel

private theorem box27136_14_gram64_run : box27136_14_gram56_right.bind (run row27136Orientation.signs 23 0xa1b5ba40b198b043b051b498b9a3ba53ba51b1988143a07450a3b9738473a0418430b1a59374a174807371437043) = box27136_14_gram64_run0 :=
  box27136_14_gram64_run0_eq

def box27136_14_gram64 : Tree 12 := .close 23 0xa1b5ba40b198b043b051b498b9a3ba53ba51b1988143a07450a3b9738473a0418430b1a59374a174807371437043
private theorem box27136_14_gram64_checked : box27136_14_gram64.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram56_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram64_run (by decide +kernel)

def box27136_14_gram56 : Tree 12 := .split 3 0x827380438473 4 7 (-62317588401187) box27136_14_gram57 box27136_14_gram64
private theorem box27136_14_gram56_checked : box27136_14_gram56.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram55_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram56_run box27136_14_gram56_left_eq box27136_14_gram56_right_eq box27136_14_gram57_checked box27136_14_gram64_checked

private def box27136_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram55_right.bind (run row27136Orientation.signs 8 0x6072a041218063949374827380737043))).map Grid.toRows)
private def box27136_14_gram65_run0 : Option (Grid 12) := box27136_14_gram65_run0Rows.map Grid.ofRows
private theorem box27136_14_gram65_run0_eq : (box27136_14_gram55_right.bind (run row27136Orientation.signs 8 0x6072a041218063949374827380737043)) = box27136_14_gram65_run0 := by decide +kernel

private theorem box27136_14_gram65_run : box27136_14_gram55_right.bind (run row27136Orientation.signs 8 0x6072a041218063949374827380737043) = box27136_14_gram65_run0 :=
  box27136_14_gram65_run0_eq

private def box27136_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram65_run0 0 0 4 7 (-62317588401187) false).map Grid.toRows)
private def box27136_14_gram65_left : Option (Grid 12) := box27136_14_gram65_leftRows.map Grid.ofRows
private theorem box27136_14_gram65_left_eq : splitChild? row27136Orientation.signs box27136_14_gram65_run0 0 0 4 7 (-62317588401187) false = box27136_14_gram65_left := by decide +kernel

private def box27136_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram65_run0 0 0 4 7 (-62317588401187) true).map Grid.toRows)
private def box27136_14_gram65_right : Option (Grid 12) := box27136_14_gram65_rightRows.map Grid.ofRows
private theorem box27136_14_gram65_right_eq : splitChild? row27136Orientation.signs box27136_14_gram65_run0 0 0 4 7 (-62317588401187) true = box27136_14_gram65_right := by decide +kernel

private def box27136_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram65_left.bind (run row27136Orientation.signs 10 0xb9a3a974978390437194a3749374a07471437043))).map Grid.toRows)
private def box27136_14_gram66_run0 : Option (Grid 12) := box27136_14_gram66_run0Rows.map Grid.ofRows
private theorem box27136_14_gram66_run0_eq : (box27136_14_gram65_left.bind (run row27136Orientation.signs 10 0xb9a3a974978390437194a3749374a07471437043)) = box27136_14_gram66_run0 := by decide +kernel

private theorem box27136_14_gram66_run : box27136_14_gram65_left.bind (run row27136Orientation.signs 10 0xb9a3a974978390437194a3749374a07471437043) = box27136_14_gram66_run0 :=
  box27136_14_gram66_run0_eq

private def box27136_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram66_run0 0 0 3 7 (137580836184574) false).map Grid.toRows)
private def box27136_14_gram66_left : Option (Grid 12) := box27136_14_gram66_leftRows.map Grid.ofRows
private theorem box27136_14_gram66_left_eq : splitChild? row27136Orientation.signs box27136_14_gram66_run0 0 0 3 7 (137580836184574) false = box27136_14_gram66_left := by decide +kernel

private def box27136_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram66_run0 0 0 3 7 (137580836184574) true).map Grid.toRows)
private def box27136_14_gram66_right : Option (Grid 12) := box27136_14_gram66_rightRows.map Grid.ofRows
private theorem box27136_14_gram66_right_eq : splitChild? row27136Orientation.signs box27136_14_gram66_run0 0 0 3 7 (137580836184574) true = box27136_14_gram66_right := by decide +kernel

private def box27136_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram66_left.bind (run row27136Orientation.signs 31 0x706276a960a9a697a6b363a0762063a960a9a697a6b3ba53769260729271ba51219063a9b198a6979276b1a5a974a1749174978381737143769292712190))).map Grid.toRows)
private def box27136_14_gram67_run0 : Option (Grid 12) := box27136_14_gram67_run0Rows.map Grid.ofRows
private theorem box27136_14_gram67_run0_eq : (box27136_14_gram66_left.bind (run row27136Orientation.signs 31 0x706276a960a9a697a6b363a0762063a960a9a697a6b3ba53769260729271ba51219063a9b198a6979276b1a5a974a1749174978381737143769292712190)) = box27136_14_gram67_run0 := by decide +kernel

private theorem box27136_14_gram67_run : box27136_14_gram66_left.bind (run row27136Orientation.signs 31 0x706276a960a9a697a6b363a0762063a960a9a697a6b3ba53769260729271ba51219063a9b198a6979276b1a5a974a1749174978381737143769292712190) = box27136_14_gram67_run0 :=
  box27136_14_gram67_run0_eq

def box27136_14_gram67 : Tree 12 := .close 31 0x706276a960a9a697a6b363a0762063a960a9a697a6b3ba53769260729271ba51219063a9b198a6979276b1a5a974a1749174978381737143769292712190
private theorem box27136_14_gram67_checked : box27136_14_gram67.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram66_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram67_run (by decide +kernel)

private def box27136_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram66_right.bind (run row27136Orientation.signs 18 0x609260727632927121909270327063a960a9a697a974a374937491749074974371437043))).map Grid.toRows)
private def box27136_14_gram68_run0 : Option (Grid 12) := box27136_14_gram68_run0Rows.map Grid.ofRows
private theorem box27136_14_gram68_run0_eq : (box27136_14_gram66_right.bind (run row27136Orientation.signs 18 0x609260727632927121909270327063a960a9a697a974a374937491749074974371437043)) = box27136_14_gram68_run0 := by decide +kernel

private theorem box27136_14_gram68_run : box27136_14_gram66_right.bind (run row27136Orientation.signs 18 0x609260727632927121909270327063a960a9a697a974a374937491749074974371437043) = box27136_14_gram68_run0 :=
  box27136_14_gram68_run0_eq

def box27136_14_gram68 : Tree 12 := .close 18 0x609260727632927121909270327063a960a9a697a974a374937491749074974371437043
private theorem box27136_14_gram68_checked : box27136_14_gram68.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram66_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram68_run (by decide +kernel)

def box27136_14_gram66 : Tree 12 := .split 10 0xb9a3a974978390437194a3749374a07471437043 3 7 (137580836184574) box27136_14_gram67 box27136_14_gram68
private theorem box27136_14_gram66_checked : box27136_14_gram66.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram65_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram66_run box27136_14_gram66_left_eq box27136_14_gram66_right_eq box27136_14_gram67_checked box27136_14_gram68_checked

private theorem box27136_14_gram69_run : box27136_14_gram65_right.bind (run row27136Orientation.signs 0 0x0) = box27136_14_gram65_right :=
  run_from_zero row27136Orientation.signs 0 box27136_14_gram65_right

private def box27136_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram65_right 0 0 3 7 (137580836184574) false).map Grid.toRows)
private def box27136_14_gram69_left : Option (Grid 12) := box27136_14_gram69_leftRows.map Grid.ofRows
private theorem box27136_14_gram69_left_eq : splitChild? row27136Orientation.signs box27136_14_gram65_right 0 0 3 7 (137580836184574) false = box27136_14_gram69_left := by decide +kernel

private def box27136_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram65_right 0 0 3 7 (137580836184574) true).map Grid.toRows)
private def box27136_14_gram69_right : Option (Grid 12) := box27136_14_gram69_rightRows.map Grid.ofRows
private theorem box27136_14_gram69_right_eq : splitChild? row27136Orientation.signs box27136_14_gram65_right 0 0 3 7 (137580836184574) true = box27136_14_gram69_right := by decide +kernel

private theorem box27136_14_gram70_run : box27136_14_gram69_left.bind (run row27136Orientation.signs 0 0x0) = box27136_14_gram69_left :=
  run_from_zero row27136Orientation.signs 0 box27136_14_gram69_left

private def box27136_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram69_left 0 0 4 7 (-58963665786939) false).map Grid.toRows)
private def box27136_14_gram70_left : Option (Grid 12) := box27136_14_gram70_leftRows.map Grid.ofRows
private theorem box27136_14_gram70_left_eq : splitChild? row27136Orientation.signs box27136_14_gram69_left 0 0 4 7 (-58963665786939) false = box27136_14_gram70_left := by decide +kernel

private def box27136_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram69_left 0 0 4 7 (-58963665786939) true).map Grid.toRows)
private def box27136_14_gram70_right : Option (Grid 12) := box27136_14_gram70_rightRows.map Grid.ofRows
private theorem box27136_14_gram70_right_eq : splitChild? row27136Orientation.signs box27136_14_gram69_left 0 0 4 7 (-58963665786939) true = box27136_14_gram70_right := by decide +kernel

private def box27136_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram70_left.bind (run row27136Orientation.signs 12 0x9276b9a3769292712190a97497837194a374937490747143))).map Grid.toRows)
private def box27136_14_gram71_run0 : Option (Grid 12) := box27136_14_gram71_run0Rows.map Grid.ofRows
private theorem box27136_14_gram71_run0_eq : (box27136_14_gram70_left.bind (run row27136Orientation.signs 12 0x9276b9a3769292712190a97497837194a374937490747143)) = box27136_14_gram71_run0 := by decide +kernel

private theorem box27136_14_gram71_run : box27136_14_gram70_left.bind (run row27136Orientation.signs 12 0x9276b9a3769292712190a97497837194a374937490747143) = box27136_14_gram71_run0 :=
  box27136_14_gram71_run0_eq

private def box27136_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram71_run0 0 0 3 7 (134821275201576) false).map Grid.toRows)
private def box27136_14_gram71_left : Option (Grid 12) := box27136_14_gram71_leftRows.map Grid.ofRows
private theorem box27136_14_gram71_left_eq : splitChild? row27136Orientation.signs box27136_14_gram71_run0 0 0 3 7 (134821275201576) false = box27136_14_gram71_left := by decide +kernel

private def box27136_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram71_run0 0 0 3 7 (134821275201576) true).map Grid.toRows)
private def box27136_14_gram71_right : Option (Grid 12) := box27136_14_gram71_rightRows.map Grid.ofRows
private theorem box27136_14_gram71_right_eq : splitChild? row27136Orientation.signs box27136_14_gram71_run0 0 0 3 7 (134821275201576) true = box27136_14_gram71_right := by decide +kernel

private def box27136_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram71_left.bind (run row27136Orientation.signs 29 0xb2a9b9a8a297b2969276a974a874b9a38473ba5376929781928184718271ba51a841a3412180b198a17491748473827381738073714370433270))).map Grid.toRows)
private def box27136_14_gram72_run0 : Option (Grid 12) := box27136_14_gram72_run0Rows.map Grid.ofRows
private theorem box27136_14_gram72_run0_eq : (box27136_14_gram71_left.bind (run row27136Orientation.signs 29 0xb2a9b9a8a297b2969276a974a874b9a38473ba5376929781928184718271ba51a841a3412180b198a17491748473827381738073714370433270)) = box27136_14_gram72_run0 := by decide +kernel

private theorem box27136_14_gram72_run : box27136_14_gram71_left.bind (run row27136Orientation.signs 29 0xb2a9b9a8a297b2969276a974a874b9a38473ba5376929781928184718271ba51a841a3412180b198a17491748473827381738073714370433270) = box27136_14_gram72_run0 :=
  box27136_14_gram72_run0_eq

def box27136_14_gram72 : Tree 12 := .close 29 0xb2a9b9a8a297b2969276a974a874b9a38473ba5376929781928184718271ba51a841a3412180b198a17491748473827381738073714370433270
private theorem box27136_14_gram72_checked : box27136_14_gram72.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram71_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram72_run (by decide +kernel)

private def box27136_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram71_right.bind (run row27136Orientation.signs 32 0x706276a960a9a697a6b363a0762063a960a9a697a974a6b3ba537692607297819271ba51218063a9b198a697b1a5a3749374a1749174a0749074978382738173807371437043))).map Grid.toRows)
private def box27136_14_gram73_run0 : Option (Grid 12) := box27136_14_gram73_run0Rows.map Grid.ofRows
private theorem box27136_14_gram73_run0_eq : (box27136_14_gram71_right.bind (run row27136Orientation.signs 32 0x706276a960a9a697a6b363a0762063a960a9a697a974a6b3ba537692607297819271ba51218063a9b198a697b1a5a3749374a1749174a0749074978382738173807371437043)) = box27136_14_gram73_run0 := by decide +kernel

private def box27136_14_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram73_run0.bind (run row27136Orientation.signs 3 0x706276a960a9))).map Grid.toRows)
private def box27136_14_gram73_run32 : Option (Grid 12) := box27136_14_gram73_run32Rows.map Grid.ofRows
private theorem box27136_14_gram73_run32_eq : (box27136_14_gram73_run0.bind (run row27136Orientation.signs 3 0x706276a960a9)) = box27136_14_gram73_run32 := by decide +kernel

private theorem box27136_14_gram73_run : box27136_14_gram71_right.bind (run row27136Orientation.signs 35 0x706276a960a9a697a6b363a0762063a960a9a697a974a6b3ba537692607297819271ba51218063a9b198a697b1a5a3749374a1749174a0749074978382738173807371437043) = box27136_14_gram73_run32 :=
  run_from_eq row27136Orientation.signs 32 3 0x706276a960a9a697a6b363a0762063a960a9a697a974a6b3ba537692607297819271ba51218063a9b198a697b1a5a3749374a1749174a0749074978382738173807371437043 box27136_14_gram73_run0_eq (box27136_14_gram73_run32_eq)

def box27136_14_gram73 : Tree 12 := .close 35 0x706276a960a9a697a6b363a0762063a960a9a697a974a6b3ba537692607297819271ba51218063a9b198a697b1a5a3749374a1749174a0749074978382738173807371437043
private theorem box27136_14_gram73_checked : box27136_14_gram73.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram71_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram73_run (by decide +kernel)

def box27136_14_gram71 : Tree 12 := .split 12 0x9276b9a3769292712190a97497837194a374937490747143 3 7 (134821275201576) box27136_14_gram72 box27136_14_gram73
private theorem box27136_14_gram71_checked : box27136_14_gram71.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram70_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram71_run box27136_14_gram71_left_eq box27136_14_gram71_right_eq box27136_14_gram72_checked box27136_14_gram73_checked

private def box27136_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram70_right.bind (run row27136Orientation.signs 32 0x706276a960a9a6979084a6b3ba5380439062ba516370762063a960a9b198a697a974907484737692b9829781928184718271a3412180a1749174a0748173807371437043))).map Grid.toRows)
private def box27136_14_gram74_run0 : Option (Grid 12) := box27136_14_gram74_run0Rows.map Grid.ofRows
private theorem box27136_14_gram74_run0_eq : (box27136_14_gram70_right.bind (run row27136Orientation.signs 32 0x706276a960a9a6979084a6b3ba5380439062ba516370762063a960a9b198a697a974907484737692b9829781928184718271a3412180a1749174a0748173807371437043)) = box27136_14_gram74_run0 := by decide +kernel

private def box27136_14_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram74_run0.bind (run row27136Orientation.signs 2 0x706276a9))).map Grid.toRows)
private def box27136_14_gram74_run32 : Option (Grid 12) := box27136_14_gram74_run32Rows.map Grid.ofRows
private theorem box27136_14_gram74_run32_eq : (box27136_14_gram74_run0.bind (run row27136Orientation.signs 2 0x706276a9)) = box27136_14_gram74_run32 := by decide +kernel

private theorem box27136_14_gram74_run : box27136_14_gram70_right.bind (run row27136Orientation.signs 34 0x706276a960a9a6979084a6b3ba5380439062ba516370762063a960a9b198a697a974907484737692b9829781928184718271a3412180a1749174a0748173807371437043) = box27136_14_gram74_run32 :=
  run_from_eq row27136Orientation.signs 32 2 0x706276a960a9a6979084a6b3ba5380439062ba516370762063a960a9b198a697a974907484737692b9829781928184718271a3412180a1749174a0748173807371437043 box27136_14_gram74_run0_eq (box27136_14_gram74_run32_eq)

def box27136_14_gram74 : Tree 12 := .close 34 0x706276a960a9a6979084a6b3ba5380439062ba516370762063a960a9b198a697a974907484737692b9829781928184718271a3412180a1749174a0748173807371437043
private theorem box27136_14_gram74_checked : box27136_14_gram74.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram70_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram74_run (by decide +kernel)

def box27136_14_gram70 : Tree 12 := .split 0 0x0 4 7 (-58963665786939) box27136_14_gram71 box27136_14_gram74
private theorem box27136_14_gram70_checked : box27136_14_gram70.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram69_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram70_run box27136_14_gram70_left_eq box27136_14_gram70_right_eq box27136_14_gram71_checked box27136_14_gram74_checked

private def box27136_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram69_right.bind (run row27136Orientation.signs 19 0x6497927676926072978192712180813097838273904380437692937491748473807371437043))).map Grid.toRows)
private def box27136_14_gram75_run0 : Option (Grid 12) := box27136_14_gram75_run0Rows.map Grid.ofRows
private theorem box27136_14_gram75_run0_eq : (box27136_14_gram69_right.bind (run row27136Orientation.signs 19 0x6497927676926072978192712180813097838273904380437692937491748473807371437043)) = box27136_14_gram75_run0 := by decide +kernel

private theorem box27136_14_gram75_run : box27136_14_gram69_right.bind (run row27136Orientation.signs 19 0x6497927676926072978192712180813097838273904380437692937491748473807371437043) = box27136_14_gram75_run0 :=
  box27136_14_gram75_run0_eq

private def box27136_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram75_run0 0 0 4 7 (-58963665786939) false).map Grid.toRows)
private def box27136_14_gram75_left : Option (Grid 12) := box27136_14_gram75_leftRows.map Grid.ofRows
private theorem box27136_14_gram75_left_eq : splitChild? row27136Orientation.signs box27136_14_gram75_run0 0 0 4 7 (-58963665786939) false = box27136_14_gram75_left := by decide +kernel

private def box27136_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram75_run0 0 0 4 7 (-58963665786939) true).map Grid.toRows)
private def box27136_14_gram75_right : Option (Grid 12) := box27136_14_gram75_rightRows.map Grid.ofRows
private theorem box27136_14_gram75_right_eq : splitChild? row27136Orientation.signs box27136_14_gram75_run0 0 0 4 7 (-58963665786939) true = box27136_14_gram75_right := by decide +kernel

private def box27136_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram75_left.bind (run row27136Orientation.signs 18 0x706276a960a9a697a6b3ba53769297819271637063a960a9a6977194a974a37471437043))).map Grid.toRows)
private def box27136_14_gram76_run0 : Option (Grid 12) := box27136_14_gram76_run0Rows.map Grid.ofRows
private theorem box27136_14_gram76_run0_eq : (box27136_14_gram75_left.bind (run row27136Orientation.signs 18 0x706276a960a9a697a6b3ba53769297819271637063a960a9a6977194a974a37471437043)) = box27136_14_gram76_run0 := by decide +kernel

private theorem box27136_14_gram76_run : box27136_14_gram75_left.bind (run row27136Orientation.signs 18 0x706276a960a9a697a6b3ba53769297819271637063a960a9a6977194a974a37471437043) = box27136_14_gram76_run0 :=
  box27136_14_gram76_run0_eq

def box27136_14_gram76 : Tree 12 := .close 18 0x706276a960a9a697a6b3ba53769297819271637063a960a9a6977194a974a37471437043
private theorem box27136_14_gram76_checked : box27136_14_gram76.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram75_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram76_run (by decide +kernel)

private def box27136_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram75_right.bind (run row27136Orientation.signs 32 0x706276a960a9a697a690762060a9a697a974a6b3ba537692607297819271ba51637063a960a9b198a6979276b1a5a974a674a374a174a07471437692b982978192717140))).map Grid.toRows)
private def box27136_14_gram77_run0 : Option (Grid 12) := box27136_14_gram77_run0Rows.map Grid.ofRows
private theorem box27136_14_gram77_run0_eq : (box27136_14_gram75_right.bind (run row27136Orientation.signs 32 0x706276a960a9a697a690762060a9a697a974a6b3ba537692607297819271ba51637063a960a9b198a6979276b1a5a974a674a374a174a07471437692b982978192717140)) = box27136_14_gram77_run0 := by decide +kernel

private def box27136_14_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram77_run0.bind (run row27136Orientation.signs 2 0x706276a9))).map Grid.toRows)
private def box27136_14_gram77_run32 : Option (Grid 12) := box27136_14_gram77_run32Rows.map Grid.ofRows
private theorem box27136_14_gram77_run32_eq : (box27136_14_gram77_run0.bind (run row27136Orientation.signs 2 0x706276a9)) = box27136_14_gram77_run32 := by decide +kernel

private theorem box27136_14_gram77_run : box27136_14_gram75_right.bind (run row27136Orientation.signs 34 0x706276a960a9a697a690762060a9a697a974a6b3ba537692607297819271ba51637063a960a9b198a6979276b1a5a974a674a374a174a07471437692b982978192717140) = box27136_14_gram77_run32 :=
  run_from_eq row27136Orientation.signs 32 2 0x706276a960a9a697a690762060a9a697a974a6b3ba537692607297819271ba51637063a960a9b198a6979276b1a5a974a674a374a174a07471437692b982978192717140 box27136_14_gram77_run0_eq (box27136_14_gram77_run32_eq)

def box27136_14_gram77 : Tree 12 := .close 34 0x706276a960a9a697a690762060a9a697a974a6b3ba537692607297819271ba51637063a960a9b198a6979276b1a5a974a674a374a174a07471437692b982978192717140
private theorem box27136_14_gram77_checked : box27136_14_gram77.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram75_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram77_run (by decide +kernel)

def box27136_14_gram75 : Tree 12 := .split 19 0x6497927676926072978192712180813097838273904380437692937491748473807371437043 4 7 (-58963665786939) box27136_14_gram76 box27136_14_gram77
private theorem box27136_14_gram75_checked : box27136_14_gram75.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram69_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram75_run box27136_14_gram75_left_eq box27136_14_gram75_right_eq box27136_14_gram76_checked box27136_14_gram77_checked

def box27136_14_gram69 : Tree 12 := .split 0 0x0 3 7 (137580836184574) box27136_14_gram70 box27136_14_gram75
private theorem box27136_14_gram69_checked : box27136_14_gram69.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram65_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram69_run box27136_14_gram69_left_eq box27136_14_gram69_right_eq box27136_14_gram70_checked box27136_14_gram75_checked

def box27136_14_gram65 : Tree 12 := .split 8 0x6072a041218063949374827380737043 4 7 (-62317588401187) box27136_14_gram66 box27136_14_gram69
private theorem box27136_14_gram65_checked : box27136_14_gram65.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram55_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram65_run box27136_14_gram65_left_eq box27136_14_gram65_right_eq box27136_14_gram66_checked box27136_14_gram69_checked

def box27136_14_gram55 : Tree 12 := .split 2 0xa194a974 3 7 (132061714218579) box27136_14_gram56 box27136_14_gram65
private theorem box27136_14_gram55_checked : box27136_14_gram55.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram45_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram55_run box27136_14_gram55_left_eq box27136_14_gram55_right_eq box27136_14_gram56_checked box27136_14_gram65_checked

def box27136_14_gram45 : Tree 12 := .split 0 0x0 4 7 (-69025433629682) box27136_14_gram46 box27136_14_gram55
private theorem box27136_14_gram45_checked : box27136_14_gram45.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram45_run box27136_14_gram45_left_eq box27136_14_gram45_right_eq box27136_14_gram46_checked box27136_14_gram55_checked

private def box27136_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram44_right.bind (run row27136Orientation.signs 32 0xa064a6b3ba53637260727642a632649063a9a6976497a297429760979276a974a374a0749783904376926072927042703270974073407430a094937490747043))).map Grid.toRows)
private def box27136_14_gram78_run0 : Option (Grid 12) := box27136_14_gram78_run0Rows.map Grid.ofRows
private theorem box27136_14_gram78_run0_eq : (box27136_14_gram44_right.bind (run row27136Orientation.signs 32 0xa064a6b3ba53637260727642a632649063a9a6976497a297429760979276a974a374a0749783904376926072927042703270974073407430a094937490747043)) = box27136_14_gram78_run0 := by decide +kernel

private theorem box27136_14_gram78_run : box27136_14_gram44_right.bind (run row27136Orientation.signs 32 0xa064a6b3ba53637260727642a632649063a9a6976497a297429760979276a974a374a0749783904376926072927042703270974073407430a094937490747043) = box27136_14_gram78_run0 :=
  box27136_14_gram78_run0_eq

def box27136_14_gram78 : Tree 12 := .close 32 0xa064a6b3ba53637260727642a632649063a9a6976497a297429760979276a974a374a0749783904376926072927042703270974073407430a094937490747043
private theorem box27136_14_gram78_checked : box27136_14_gram78.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram78_run (by decide +kernel)

def box27136_14_gram44 : Tree 12 := .split 3 0xa1947194a974 3 7 (143099958150569) box27136_14_gram45 box27136_14_gram78
theorem box27136_14_gram44_checked : box27136_14_gram44.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram44_run box27136_14_gram44_left_eq box27136_14_gram44_right_eq box27136_14_gram45_checked box27136_14_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
