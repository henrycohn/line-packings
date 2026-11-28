module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box13.Bounds

/-! # Gram checks for row 27702 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram53_left.bind (run row27702Orientation.signs 3 0xa3b8a1b5ba53))).map Grid.toRows)
private def box27702_13_gram54_run0 : Option (Grid 12) := box27702_13_gram54_run0Rows.map Grid.ofRows
private theorem box27702_13_gram54_run0_eq : (box27702_13_gram53_left.bind (run row27702Orientation.signs 3 0xa3b8a1b5ba53)) = box27702_13_gram54_run0 := by decide +kernel

private theorem box27702_13_gram54_run : box27702_13_gram53_left.bind (run row27702Orientation.signs 3 0xa3b8a1b5ba53) = box27702_13_gram54_run0 :=
  box27702_13_gram54_run0_eq

private def box27702_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram54_run0 0 0 1 11 (87091604822939) false).map Grid.toRows)
private def box27702_13_gram54_left : Option (Grid 12) := box27702_13_gram54_leftRows.map Grid.ofRows
private theorem box27702_13_gram54_left_eq : splitChild? row27702Orientation.signs box27702_13_gram54_run0 0 0 1 11 (87091604822939) false = box27702_13_gram54_left := by decide +kernel

private def box27702_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram54_run0 0 0 1 11 (87091604822939) true).map Grid.toRows)
private def box27702_13_gram54_right : Option (Grid 12) := box27702_13_gram54_rightRows.map Grid.ofRows
private theorem box27702_13_gram54_right_eq : splitChild? row27702Orientation.signs box27702_13_gram54_run0 0 0 1 11 (87091604822939) true = box27702_13_gram54_right := by decide +kernel

private def box27702_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram54_left.bind (run row27702Orientation.signs 2 0x84b143b1))).map Grid.toRows)
private def box27702_13_gram55_run0 : Option (Grid 12) := box27702_13_gram55_run0Rows.map Grid.ofRows
private theorem box27702_13_gram55_run0_eq : (box27702_13_gram54_left.bind (run row27702Orientation.signs 2 0x84b143b1)) = box27702_13_gram55_run0 := by decide +kernel

private theorem box27702_13_gram55_run : box27702_13_gram54_left.bind (run row27702Orientation.signs 2 0x84b143b1) = box27702_13_gram55_run0 :=
  box27702_13_gram55_run0_eq

private def box27702_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram55_run0 0 0 3 11 (-109994842291822) false).map Grid.toRows)
private def box27702_13_gram55_left : Option (Grid 12) := box27702_13_gram55_leftRows.map Grid.ofRows
private theorem box27702_13_gram55_left_eq : splitChild? row27702Orientation.signs box27702_13_gram55_run0 0 0 3 11 (-109994842291822) false = box27702_13_gram55_left := by decide +kernel

private def box27702_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram55_run0 0 0 3 11 (-109994842291822) true).map Grid.toRows)
private def box27702_13_gram55_right : Option (Grid 12) := box27702_13_gram55_rightRows.map Grid.ofRows
private theorem box27702_13_gram55_right_eq : splitChild? row27702Orientation.signs box27702_13_gram55_run0 0 0 3 11 (-109994842291822) true = box27702_13_gram55_right := by decide +kernel

private def box27702_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram55_left.bind (run row27702Orientation.signs 10 0xa6b565b363b9a3b880b498b384b3ba5343b1b031))).map Grid.toRows)
private def box27702_13_gram56_run0 : Option (Grid 12) := box27702_13_gram56_run0Rows.map Grid.ofRows
private theorem box27702_13_gram56_run0_eq : (box27702_13_gram55_left.bind (run row27702Orientation.signs 10 0xa6b565b363b9a3b880b498b384b3ba5343b1b031)) = box27702_13_gram56_run0 := by decide +kernel

private theorem box27702_13_gram56_run : box27702_13_gram55_left.bind (run row27702Orientation.signs 10 0xa6b565b363b9a3b880b498b384b3ba5343b1b031) = box27702_13_gram56_run0 :=
  box27702_13_gram56_run0_eq

private def box27702_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram56_run0 0 0 1 11 (77190052702837) false).map Grid.toRows)
private def box27702_13_gram56_left : Option (Grid 12) := box27702_13_gram56_leftRows.map Grid.ofRows
private theorem box27702_13_gram56_left_eq : splitChild? row27702Orientation.signs box27702_13_gram56_run0 0 0 1 11 (77190052702837) false = box27702_13_gram56_left := by decide +kernel

private def box27702_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram56_run0 0 0 1 11 (77190052702837) true).map Grid.toRows)
private def box27702_13_gram56_right : Option (Grid 12) := box27702_13_gram56_rightRows.map Grid.ofRows
private theorem box27702_13_gram56_right_eq : splitChild? row27702Orientation.signs box27702_13_gram56_run0 0 0 1 11 (77190052702837) true = box27702_13_gram56_right := by decide +kernel

private def box27702_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram56_left.bind (run row27702Orientation.signs 1 0x8493))).map Grid.toRows)
private def box27702_13_gram57_run0 : Option (Grid 12) := box27702_13_gram57_run0Rows.map Grid.ofRows
private theorem box27702_13_gram57_run0_eq : (box27702_13_gram56_left.bind (run row27702Orientation.signs 1 0x8493)) = box27702_13_gram57_run0 := by decide +kernel

private theorem box27702_13_gram57_run : box27702_13_gram56_left.bind (run row27702Orientation.signs 1 0x8493) = box27702_13_gram57_run0 :=
  box27702_13_gram57_run0_eq

private def box27702_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram57_run0 0 0 3 11 (-119891356646197) false).map Grid.toRows)
private def box27702_13_gram57_left : Option (Grid 12) := box27702_13_gram57_leftRows.map Grid.ofRows
private theorem box27702_13_gram57_left_eq : splitChild? row27702Orientation.signs box27702_13_gram57_run0 0 0 3 11 (-119891356646197) false = box27702_13_gram57_left := by decide +kernel

private def box27702_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram57_run0 0 0 3 11 (-119891356646197) true).map Grid.toRows)
private def box27702_13_gram57_right : Option (Grid 12) := box27702_13_gram57_rightRows.map Grid.ofRows
private theorem box27702_13_gram57_right_eq : splitChild? row27702Orientation.signs box27702_13_gram57_run0 0 0 3 11 (-119891356646197) true = box27702_13_gram57_right := by decide +kernel

private def box27702_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram57_left.bind (run row27702Orientation.signs 32 0x42a7a263a65342b032b03250a4b865b3b263ba5350b1b261534121603250521052b6618465b3b06284b154b15341b490216061b3849381939083608354b1b490549086b963b9a3b8618498b364b391b380b39083ba5380b150b1b031))).map Grid.toRows)
private def box27702_13_gram58_run0 : Option (Grid 12) := box27702_13_gram58_run0Rows.map Grid.ofRows
private theorem box27702_13_gram58_run0_eq : (box27702_13_gram57_left.bind (run row27702Orientation.signs 32 0x42a7a263a65342b032b03250a4b865b3b263ba5350b1b261534121603250521052b6618465b3b06284b154b15341b490216061b3849381939083608354b1b490549086b963b9a3b8618498b364b391b380b39083ba5380b150b1b031)) = box27702_13_gram58_run0 := by decide +kernel

private def box27702_13_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram58_run0.bind (run row27702Orientation.signs 14 0x42a7a263a65342b032b03250a4b865b3b263ba5350b1b26153412160))).map Grid.toRows)
private def box27702_13_gram58_run32 : Option (Grid 12) := box27702_13_gram58_run32Rows.map Grid.ofRows
private theorem box27702_13_gram58_run32_eq : (box27702_13_gram58_run0.bind (run row27702Orientation.signs 14 0x42a7a263a65342b032b03250a4b865b3b263ba5350b1b26153412160)) = box27702_13_gram58_run32 := by decide +kernel

private theorem box27702_13_gram58_run : box27702_13_gram57_left.bind (run row27702Orientation.signs 46 0x42a7a263a65342b032b03250a4b865b3b263ba5350b1b261534121603250521052b6618465b3b06284b154b15341b490216061b3849381939083608354b1b490549086b963b9a3b8618498b364b391b380b39083ba5380b150b1b031) = box27702_13_gram58_run32 :=
  run_from_eq row27702Orientation.signs 32 14 0x42a7a263a65342b032b03250a4b865b3b263ba5350b1b261534121603250521052b6618465b3b06284b154b15341b490216061b3849381939083608354b1b490549086b963b9a3b8618498b364b391b380b39083ba5380b150b1b031 box27702_13_gram58_run0_eq (box27702_13_gram58_run32_eq)

def box27702_13_gram58 : Tree 12 := .close 46 0x42a7a263a65342b032b03250a4b865b3b263ba5350b1b261534121603250521052b6618465b3b06284b154b15341b490216061b3849381939083608354b1b490549086b963b9a3b8618498b364b391b380b39083ba5380b150b1b031
private theorem box27702_13_gram58_checked : box27702_13_gram58.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram57_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram58_run (by decide +kernel)

private def box27702_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram57_right.bind (run row27702Orientation.signs 32 0xb42042a7a263a25352b1b26121b03210a653b261526121b0a4b861b565b3ba5353b1b261534121b0b490618461b38493908354b16481b26121b0549086b963b9618498b364b361b380b3908380b150b1b031))).map Grid.toRows)
private def box27702_13_gram59_run0 : Option (Grid 12) := box27702_13_gram59_run0Rows.map Grid.ofRows
private theorem box27702_13_gram59_run0_eq : (box27702_13_gram57_right.bind (run row27702Orientation.signs 32 0xb42042a7a263a25352b1b26121b03210a653b261526121b0a4b861b565b3ba5353b1b261534121b0b490618461b38493908354b16481b26121b0549086b963b9618498b364b361b380b3908380b150b1b031)) = box27702_13_gram59_run0 := by decide +kernel

private def box27702_13_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram59_run0.bind (run row27702Orientation.signs 9 0xb42042a7a263a25352b1b26121b03210a653))).map Grid.toRows)
private def box27702_13_gram59_run32 : Option (Grid 12) := box27702_13_gram59_run32Rows.map Grid.ofRows
private theorem box27702_13_gram59_run32_eq : (box27702_13_gram59_run0.bind (run row27702Orientation.signs 9 0xb42042a7a263a25352b1b26121b03210a653)) = box27702_13_gram59_run32 := by decide +kernel

private theorem box27702_13_gram59_run : box27702_13_gram57_right.bind (run row27702Orientation.signs 41 0xb42042a7a263a25352b1b26121b03210a653b261526121b0a4b861b565b3ba5353b1b261534121b0b490618461b38493908354b16481b26121b0549086b963b9618498b364b361b380b3908380b150b1b031) = box27702_13_gram59_run32 :=
  run_from_eq row27702Orientation.signs 32 9 0xb42042a7a263a25352b1b26121b03210a653b261526121b0a4b861b565b3ba5353b1b261534121b0b490618461b38493908354b16481b26121b0549086b963b9618498b364b361b380b3908380b150b1b031 box27702_13_gram59_run0_eq (box27702_13_gram59_run32_eq)

def box27702_13_gram59 : Tree 12 := .close 41 0xb42042a7a263a25352b1b26121b03210a653b261526121b0a4b861b565b3ba5353b1b261534121b0b490618461b38493908354b16481b26121b0549086b963b9618498b364b361b380b3908380b150b1b031
private theorem box27702_13_gram59_checked : box27702_13_gram59.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram57_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram59_run (by decide +kernel)

def box27702_13_gram57 : Tree 12 := .split 1 0x8493 3 11 (-119891356646197) box27702_13_gram58 box27702_13_gram59
private theorem box27702_13_gram57_checked : box27702_13_gram57.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram57_run box27702_13_gram57_left_eq box27702_13_gram57_right_eq box27702_13_gram58_checked box27702_13_gram59_checked

private def box27702_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram56_right.bind (run row27702Orientation.signs 8 0x534154b1549043b180b150b1b041b031))).map Grid.toRows)
private def box27702_13_gram60_run0 : Option (Grid 12) := box27702_13_gram60_run0Rows.map Grid.ofRows
private theorem box27702_13_gram60_run0_eq : (box27702_13_gram56_right.bind (run row27702Orientation.signs 8 0x534154b1549043b180b150b1b041b031)) = box27702_13_gram60_run0 := by decide +kernel

private theorem box27702_13_gram60_run : box27702_13_gram56_right.bind (run row27702Orientation.signs 8 0x534154b1549043b180b150b1b041b031) = box27702_13_gram60_run0 :=
  box27702_13_gram60_run0_eq

private def box27702_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram60_run0 0 0 3 11 (-119891356646197) false).map Grid.toRows)
private def box27702_13_gram60_left : Option (Grid 12) := box27702_13_gram60_leftRows.map Grid.ofRows
private theorem box27702_13_gram60_left_eq : splitChild? row27702Orientation.signs box27702_13_gram60_run0 0 0 3 11 (-119891356646197) false = box27702_13_gram60_left := by decide +kernel

private def box27702_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram60_run0 0 0 3 11 (-119891356646197) true).map Grid.toRows)
private def box27702_13_gram60_right : Option (Grid 12) := box27702_13_gram60_rightRows.map Grid.ofRows
private theorem box27702_13_gram60_right_eq : splitChild? row27702Orientation.signs box27702_13_gram60_run0 0 0 3 11 (-119891356646197) true = box27702_13_gram60_right := by decide +kernel

private def box27702_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram60_left.bind (run row27702Orientation.signs 24 0x642042a764b3a263a653403142b032b0b260321063b960b9a4b8a3b821b665b361b3b4938493908360b243b180b1b031))).map Grid.toRows)
private def box27702_13_gram61_run0 : Option (Grid 12) := box27702_13_gram61_run0Rows.map Grid.ofRows
private theorem box27702_13_gram61_run0_eq : (box27702_13_gram60_left.bind (run row27702Orientation.signs 24 0x642042a764b3a263a653403142b032b0b260321063b960b9a4b8a3b821b665b361b3b4938493908360b243b180b1b031)) = box27702_13_gram61_run0 := by decide +kernel

private theorem box27702_13_gram61_run : box27702_13_gram60_left.bind (run row27702Orientation.signs 24 0x642042a764b3a263a653403142b032b0b260321063b960b9a4b8a3b821b665b361b3b4938493908360b243b180b1b031) = box27702_13_gram61_run0 :=
  box27702_13_gram61_run0_eq

def box27702_13_gram61 : Tree 12 := .close 24 0x642042a764b3a263a653403142b032b0b260321063b960b9a4b8a3b821b665b361b3b4938493908360b243b180b1b031
private theorem box27702_13_gram61_checked : box27702_13_gram61.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram60_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram61_run (by decide +kernel)

private def box27702_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram60_right.bind (run row27702Orientation.signs 32 0xb42042a7b263a263a25352903210a653a2b121905260a4b892b695b365b3b263ba53b26153413210526354b15261b49021603250914052b6618465b361b3849390836083526186b963b9a1b5618498b365b364b391b361b380b3))).map Grid.toRows)
private def box27702_13_gram62_run0 : Option (Grid 12) := box27702_13_gram62_run0Rows.map Grid.ofRows
private theorem box27702_13_gram62_run0_eq : (box27702_13_gram60_right.bind (run row27702Orientation.signs 32 0xb42042a7b263a263a25352903210a653a2b121905260a4b892b695b365b3b263ba53b26153413210526354b15261b49021603250914052b6618465b361b3849390836083526186b963b9a1b5618498b365b364b391b361b380b3)) = box27702_13_gram62_run0 := by decide +kernel

private def box27702_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram62_run0.bind (run row27702Orientation.signs 13 0xb42042a7b263a263a25352903210a653a2b121905260a4b892b6))).map Grid.toRows)
private def box27702_13_gram62_run32 : Option (Grid 12) := box27702_13_gram62_run32Rows.map Grid.ofRows
private theorem box27702_13_gram62_run32_eq : (box27702_13_gram62_run0.bind (run row27702Orientation.signs 13 0xb42042a7b263a263a25352903210a653a2b121905260a4b892b6)) = box27702_13_gram62_run32 := by decide +kernel

private theorem box27702_13_gram62_run : box27702_13_gram60_right.bind (run row27702Orientation.signs 45 0xb42042a7b263a263a25352903210a653a2b121905260a4b892b695b365b3b263ba53b26153413210526354b15261b49021603250914052b6618465b361b3849390836083526186b963b9a1b5618498b365b364b391b361b380b3) = box27702_13_gram62_run32 :=
  run_from_eq row27702Orientation.signs 32 13 0xb42042a7b263a263a25352903210a653a2b121905260a4b892b695b365b3b263ba53b26153413210526354b15261b49021603250914052b6618465b361b3849390836083526186b963b9a1b5618498b365b364b391b361b380b3 box27702_13_gram62_run0_eq (box27702_13_gram62_run32_eq)

def box27702_13_gram62 : Tree 12 := .close 45 0xb42042a7b263a263a25352903210a653a2b121905260a4b892b695b365b3b263ba53b26153413210526354b15261b49021603250914052b6618465b361b3849390836083526186b963b9a1b5618498b365b364b391b361b380b3
private theorem box27702_13_gram62_checked : box27702_13_gram62.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram60_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram62_run (by decide +kernel)

def box27702_13_gram60 : Tree 12 := .split 8 0x534154b1549043b180b150b1b041b031 3 11 (-119891356646197) box27702_13_gram61 box27702_13_gram62
private theorem box27702_13_gram60_checked : box27702_13_gram60.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram60_run box27702_13_gram60_left_eq box27702_13_gram60_right_eq box27702_13_gram61_checked box27702_13_gram62_checked

def box27702_13_gram56 : Tree 12 := .split 10 0xa6b565b363b9a3b880b498b384b3ba5343b1b031 1 11 (77190052702837) box27702_13_gram57 box27702_13_gram60
private theorem box27702_13_gram56_checked : box27702_13_gram56.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram56_run box27702_13_gram56_left_eq box27702_13_gram56_right_eq box27702_13_gram57_checked box27702_13_gram60_checked

private def box27702_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram55_right.bind (run row27702Orientation.signs 10 0x856365b365b1618486b361b3849363b998b364b3))).map Grid.toRows)
private def box27702_13_gram63_run0 : Option (Grid 12) := box27702_13_gram63_run0Rows.map Grid.ofRows
private theorem box27702_13_gram63_run0_eq : (box27702_13_gram55_right.bind (run row27702Orientation.signs 10 0x856365b365b1618486b361b3849363b998b364b3)) = box27702_13_gram63_run0 := by decide +kernel

private theorem box27702_13_gram63_run : box27702_13_gram55_right.bind (run row27702Orientation.signs 10 0x856365b365b1618486b361b3849363b998b364b3) = box27702_13_gram63_run0 :=
  box27702_13_gram63_run0_eq

private def box27702_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram63_run0 0 0 1 11 (77190052702837) false).map Grid.toRows)
private def box27702_13_gram63_left : Option (Grid 12) := box27702_13_gram63_leftRows.map Grid.ofRows
private theorem box27702_13_gram63_left_eq : splitChild? row27702Orientation.signs box27702_13_gram63_run0 0 0 1 11 (77190052702837) false = box27702_13_gram63_left := by decide +kernel

private def box27702_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram63_run0 0 0 1 11 (77190052702837) true).map Grid.toRows)
private def box27702_13_gram63_right : Option (Grid 12) := box27702_13_gram63_rightRows.map Grid.ofRows
private theorem box27702_13_gram63_right_eq : splitChild? row27702Orientation.signs box27702_13_gram63_run0 0 0 1 11 (77190052702837) true = box27702_13_gram63_right := by decide +kernel

private def box27702_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram63_left.bind (run row27702Orientation.signs 29 0x21b0b2633261321021b0a9b8a4b8ba8585b184b1a2b1b26121b08163b261526121b082b691b661b3b261403121b061b595b365b353b143b1b031))).map Grid.toRows)
private def box27702_13_gram64_run0 : Option (Grid 12) := box27702_13_gram64_run0Rows.map Grid.ofRows
private theorem box27702_13_gram64_run0_eq : (box27702_13_gram63_left.bind (run row27702Orientation.signs 29 0x21b0b2633261321021b0a9b8a4b8ba8585b184b1a2b1b26121b08163b261526121b082b691b661b3b261403121b061b595b365b353b143b1b031)) = box27702_13_gram64_run0 := by decide +kernel

private theorem box27702_13_gram64_run : box27702_13_gram63_left.bind (run row27702Orientation.signs 29 0x21b0b2633261321021b0a9b8a4b8ba8585b184b1a2b1b26121b08163b261526121b082b691b661b3b261403121b061b595b365b353b143b1b031) = box27702_13_gram64_run0 :=
  box27702_13_gram64_run0_eq

private def box27702_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram64_run0 0 0 3 11 (-100098327937447) false).map Grid.toRows)
private def box27702_13_gram64_left : Option (Grid 12) := box27702_13_gram64_leftRows.map Grid.ofRows
private theorem box27702_13_gram64_left_eq : splitChild? row27702Orientation.signs box27702_13_gram64_run0 0 0 3 11 (-100098327937447) false = box27702_13_gram64_left := by decide +kernel

private def box27702_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram64_run0 0 0 3 11 (-100098327937447) true).map Grid.toRows)
private def box27702_13_gram64_right : Option (Grid 12) := box27702_13_gram64_rightRows.map Grid.ofRows
private theorem box27702_13_gram64_right_eq : splitChild? row27702Orientation.signs box27702_13_gram64_run0 0 0 3 11 (-100098327937447) true = box27702_13_gram64_right := by decide +kernel

private def box27702_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram64_left.bind (run row27702Orientation.signs 32 0xb94242b1b2419241b42121b0b24042a792b3a253a472a2b152b142b1b261326121b0a490321063b9a9b8a3b8a0b5a09598b395b391b361b3b263ba53905353b150b1b031))).map Grid.toRows)
private def box27702_13_gram65_run0 : Option (Grid 12) := box27702_13_gram65_run0Rows.map Grid.ofRows
private theorem box27702_13_gram65_run0_eq : (box27702_13_gram64_left.bind (run row27702Orientation.signs 32 0xb94242b1b2419241b42121b0b24042a792b3a253a472a2b152b142b1b261326121b0a490321063b9a9b8a3b8a0b5a09598b395b391b361b3b263ba53905353b150b1b031)) = box27702_13_gram65_run0 := by decide +kernel

private def box27702_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram65_run0.bind (run row27702Orientation.signs 2 0xb94242b1))).map Grid.toRows)
private def box27702_13_gram65_run32 : Option (Grid 12) := box27702_13_gram65_run32Rows.map Grid.ofRows
private theorem box27702_13_gram65_run32_eq : (box27702_13_gram65_run0.bind (run row27702Orientation.signs 2 0xb94242b1)) = box27702_13_gram65_run32 := by decide +kernel

private theorem box27702_13_gram65_run : box27702_13_gram64_left.bind (run row27702Orientation.signs 34 0xb94242b1b2419241b42121b0b24042a792b3a253a472a2b152b142b1b261326121b0a490321063b9a9b8a3b8a0b5a09598b395b391b361b3b263ba53905353b150b1b031) = box27702_13_gram65_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0xb94242b1b2419241b42121b0b24042a792b3a253a472a2b152b142b1b261326121b0a490321063b9a9b8a3b8a0b5a09598b395b391b361b3b263ba53905353b150b1b031 box27702_13_gram65_run0_eq (box27702_13_gram65_run32_eq)

def box27702_13_gram65 : Tree 12 := .close 34 0xb94242b1b2419241b42121b0b24042a792b3a253a472a2b152b142b1b261326121b0a490321063b9a9b8a3b8a0b5a09598b395b391b361b3b263ba53905353b150b1b031
private theorem box27702_13_gram65_checked : box27702_13_gram65.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram64_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram65_run (by decide +kernel)

private def box27702_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram64_right.bind (run row27702Orientation.signs 32 0x924042a7a295a27492835263a472a2b152b1b2618261326142319031403121b0a49086b963b9a9b842a7a1b5a0b5a09598b395b365b391b381b361b3b263ba53a2539053613253b143b152b132b150b140b1b0313210))).map Grid.toRows)
private def box27702_13_gram66_run0 : Option (Grid 12) := box27702_13_gram66_run0Rows.map Grid.ofRows
private theorem box27702_13_gram66_run0_eq : (box27702_13_gram64_right.bind (run row27702Orientation.signs 32 0x924042a7a295a27492835263a472a2b152b1b2618261326142319031403121b0a49086b963b9a9b842a7a1b5a0b5a09598b395b365b391b381b361b3b263ba53a2539053613253b143b152b132b150b140b1b0313210)) = box27702_13_gram66_run0 := by decide +kernel

private def box27702_13_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram66_run0.bind (run row27702Orientation.signs 11 0x924042a7a295a27492835263a472a2b152b1b2618261))).map Grid.toRows)
private def box27702_13_gram66_run32 : Option (Grid 12) := box27702_13_gram66_run32Rows.map Grid.ofRows
private theorem box27702_13_gram66_run32_eq : (box27702_13_gram66_run0.bind (run row27702Orientation.signs 11 0x924042a7a295a27492835263a472a2b152b1b2618261)) = box27702_13_gram66_run32 := by decide +kernel

private theorem box27702_13_gram66_run : box27702_13_gram64_right.bind (run row27702Orientation.signs 43 0x924042a7a295a27492835263a472a2b152b1b2618261326142319031403121b0a49086b963b9a9b842a7a1b5a0b5a09598b395b365b391b381b361b3b263ba53a2539053613253b143b152b132b150b140b1b0313210) = box27702_13_gram66_run32 :=
  run_from_eq row27702Orientation.signs 32 11 0x924042a7a295a27492835263a472a2b152b1b2618261326142319031403121b0a49086b963b9a9b842a7a1b5a0b5a09598b395b365b391b381b361b3b263ba53a2539053613253b143b152b132b150b140b1b0313210 box27702_13_gram66_run0_eq (box27702_13_gram66_run32_eq)

def box27702_13_gram66 : Tree 12 := .close 43 0x924042a7a295a27492835263a472a2b152b1b2618261326142319031403121b0a49086b963b9a9b842a7a1b5a0b5a09598b395b365b391b381b361b3b263ba53a2539053613253b143b152b132b150b140b1b0313210
private theorem box27702_13_gram66_checked : box27702_13_gram66.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram64_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram66_run (by decide +kernel)

def box27702_13_gram64 : Tree 12 := .split 29 0x21b0b2633261321021b0a9b8a4b8ba8585b184b1a2b1b26121b08163b261526121b082b691b661b3b261403121b061b595b365b353b143b1b031 3 11 (-100098327937447) box27702_13_gram65 box27702_13_gram66
private theorem box27702_13_gram64_checked : box27702_13_gram64.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram63_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram64_run box27702_13_gram64_left_eq box27702_13_gram64_right_eq box27702_13_gram65_checked box27702_13_gram66_checked

private def box27702_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram63_right.bind (run row27702Orientation.signs 14 0xa6b561b565b3534154b1549091403210403121b084b143b150b1b031))).map Grid.toRows)
private def box27702_13_gram67_run0 : Option (Grid 12) := box27702_13_gram67_run0Rows.map Grid.ofRows
private theorem box27702_13_gram67_run0_eq : (box27702_13_gram63_right.bind (run row27702Orientation.signs 14 0xa6b561b565b3534154b1549091403210403121b084b143b150b1b031)) = box27702_13_gram67_run0 := by decide +kernel

private theorem box27702_13_gram67_run : box27702_13_gram63_right.bind (run row27702Orientation.signs 14 0xa6b561b565b3534154b1549091403210403121b084b143b150b1b031) = box27702_13_gram67_run0 :=
  box27702_13_gram67_run0_eq

private def box27702_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram67_run0 0 0 3 11 (-100098327937447) false).map Grid.toRows)
private def box27702_13_gram67_left : Option (Grid 12) := box27702_13_gram67_leftRows.map Grid.ofRows
private theorem box27702_13_gram67_left_eq : splitChild? row27702Orientation.signs box27702_13_gram67_run0 0 0 3 11 (-100098327937447) false = box27702_13_gram67_left := by decide +kernel

private def box27702_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram67_run0 0 0 3 11 (-100098327937447) true).map Grid.toRows)
private def box27702_13_gram67_right : Option (Grid 12) := box27702_13_gram67_rightRows.map Grid.ofRows
private theorem box27702_13_gram67_right_eq : splitChild? row27702Orientation.signs box27702_13_gram67_run0 0 0 3 11 (-100098327937447) true = box27702_13_gram67_right := by decide +kernel

private def box27702_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram67_left.bind (run row27702Orientation.signs 32 0xb942924142b021b0b240b42042a7a274a25352b1b261326142b021b0321042a791b3a2b1b26121b0a4b891b661b38493b263ba53b261526163b9a3b8a1b561b598b365b361b3ba5353b143b1b031))).map Grid.toRows)
private def box27702_13_gram68_run0 : Option (Grid 12) := box27702_13_gram68_run0Rows.map Grid.ofRows
private theorem box27702_13_gram68_run0_eq : (box27702_13_gram67_left.bind (run row27702Orientation.signs 32 0xb942924142b021b0b240b42042a7a274a25352b1b261326142b021b0321042a791b3a2b1b26121b0a4b891b661b38493b263ba53b261526163b9a3b8a1b561b598b365b361b3ba5353b143b1b031)) = box27702_13_gram68_run0 := by decide +kernel

private def box27702_13_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram68_run0.bind (run row27702Orientation.signs 7 0xb942924142b021b0b240b42042a7))).map Grid.toRows)
private def box27702_13_gram68_run32 : Option (Grid 12) := box27702_13_gram68_run32Rows.map Grid.ofRows
private theorem box27702_13_gram68_run32_eq : (box27702_13_gram68_run0.bind (run row27702Orientation.signs 7 0xb942924142b021b0b240b42042a7)) = box27702_13_gram68_run32 := by decide +kernel

private theorem box27702_13_gram68_run : box27702_13_gram67_left.bind (run row27702Orientation.signs 39 0xb942924142b021b0b240b42042a7a274a25352b1b261326142b021b0321042a791b3a2b1b26121b0a4b891b661b38493b263ba53b261526163b9a3b8a1b561b598b365b361b3ba5353b143b1b031) = box27702_13_gram68_run32 :=
  run_from_eq row27702Orientation.signs 32 7 0xb942924142b021b0b240b42042a7a274a25352b1b261326142b021b0321042a791b3a2b1b26121b0a4b891b661b38493b263ba53b261526163b9a3b8a1b561b598b365b361b3ba5353b143b1b031 box27702_13_gram68_run0_eq (box27702_13_gram68_run32_eq)

def box27702_13_gram68 : Tree 12 := .close 39 0xb942924142b021b0b240b42042a7a274a25352b1b261326142b021b0321042a791b3a2b1b26121b0a4b891b661b38493b263ba53b261526163b9a3b8a1b561b598b365b361b3ba5353b143b1b031
private theorem box27702_13_gram68_checked : box27702_13_gram68.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram67_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram68_run (by decide +kernel)

private def box27702_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram67_right.bind (run row27702Orientation.signs 32 0xa074a4b3ba93b493ba5340b2b492b392a392a0927092a9729742904242b19241b421432121b097a0a9709740b2403210a9b842a7a2959263ba53a47270629742764252b16481b2613261924142b021b0a4903210a9b8a3b842a792b6a095ba858563ba53605385b1a281b261a2618261526121b0a9b8a4b8a3b8a1b5ba8586b365b361b3849385638163ba53a65390534391b26121b0823086b963b9a3b8a0b598b386b395b365b391b361b3ba5353b150b1b031))).map Grid.toRows)
private def box27702_13_gram69_run0 : Option (Grid 12) := box27702_13_gram69_run0Rows.map Grid.ofRows
private theorem box27702_13_gram69_run0_eq : (box27702_13_gram67_right.bind (run row27702Orientation.signs 32 0xa074a4b3ba93b493ba5340b2b492b392a392a0927092a9729742904242b19241b421432121b097a0a9709740b2403210a9b842a7a2959263ba53a47270629742764252b16481b2613261924142b021b0a4903210a9b8a3b842a792b6a095ba858563ba53605385b1a281b261a2618261526121b0a9b8a4b8a3b8a1b5ba8586b365b361b3849385638163ba53a65390534391b26121b0823086b963b9a3b8a0b598b386b395b365b391b361b3ba5353b150b1b031)) = box27702_13_gram69_run0 := by decide +kernel

private def box27702_13_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram69_run0.bind (run row27702Orientation.signs 32 0xa074a4b3ba93b493ba5340b2b492b392a392a0927092a9729742904242b19241b421432121b097a0a9709740b2403210a9b842a7a2959263ba53a47270629742764252b16481b2613261924142b021b0a4903210a9b8a3b842a792b6a095ba858563ba53605385b1a281b261a2618261526121b0))).map Grid.toRows)
private def box27702_13_gram69_run32 : Option (Grid 12) := box27702_13_gram69_run32Rows.map Grid.ofRows
private theorem box27702_13_gram69_run32_eq : (box27702_13_gram69_run0.bind (run row27702Orientation.signs 32 0xa074a4b3ba93b493ba5340b2b492b392a392a0927092a9729742904242b19241b421432121b097a0a9709740b2403210a9b842a7a2959263ba53a47270629742764252b16481b2613261924142b021b0a4903210a9b8a3b842a792b6a095ba858563ba53605385b1a281b261a2618261526121b0)) = box27702_13_gram69_run32 := by decide +kernel

private def box27702_13_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram69_run32.bind (run row27702Orientation.signs 26 0xa074a4b3ba93b493ba5340b2b492b392a392a0927092a9729742904242b19241b421432121b097a0a9709740b2403210a9b842a7))).map Grid.toRows)
private def box27702_13_gram69_run64 : Option (Grid 12) := box27702_13_gram69_run64Rows.map Grid.ofRows
private theorem box27702_13_gram69_run64_eq : (box27702_13_gram69_run32.bind (run row27702Orientation.signs 26 0xa074a4b3ba93b493ba5340b2b492b392a392a0927092a9729742904242b19241b421432121b097a0a9709740b2403210a9b842a7)) = box27702_13_gram69_run64 := by decide +kernel

private theorem box27702_13_gram69_run : box27702_13_gram67_right.bind (run row27702Orientation.signs 90 0xa074a4b3ba93b493ba5340b2b492b392a392a0927092a9729742904242b19241b421432121b097a0a9709740b2403210a9b842a7a2959263ba53a47270629742764252b16481b2613261924142b021b0a4903210a9b8a3b842a792b6a095ba858563ba53605385b1a281b261a2618261526121b0a9b8a4b8a3b8a1b5ba8586b365b361b3849385638163ba53a65390534391b26121b0823086b963b9a3b8a0b598b386b395b365b391b361b3ba5353b150b1b031) = box27702_13_gram69_run64 :=
  run_from_eq row27702Orientation.signs 32 58 0xa074a4b3ba93b493ba5340b2b492b392a392a0927092a9729742904242b19241b421432121b097a0a9709740b2403210a9b842a7a2959263ba53a47270629742764252b16481b2613261924142b021b0a4903210a9b8a3b842a792b6a095ba858563ba53605385b1a281b261a2618261526121b0a9b8a4b8a3b8a1b5ba8586b365b361b3849385638163ba53a65390534391b26121b0823086b963b9a3b8a0b598b386b395b365b391b361b3ba5353b150b1b031 box27702_13_gram69_run0_eq (run_from_eq row27702Orientation.signs 32 26 0xa074a4b3ba93b493ba5340b2b492b392a392a0927092a9729742904242b19241b421432121b097a0a9709740b2403210a9b842a7a2959263ba53a47270629742764252b16481b2613261924142b021b0a4903210a9b8a3b842a792b6a095ba858563ba53605385b1a281b261a2618261526121b0 box27702_13_gram69_run32_eq (box27702_13_gram69_run64_eq))

def box27702_13_gram69 : Tree 12 := .close 90 0xa074a4b3ba93b493ba5340b2b492b392a392a0927092a9729742904242b19241b421432121b097a0a9709740b2403210a9b842a7a2959263ba53a47270629742764252b16481b2613261924142b021b0a4903210a9b8a3b842a792b6a095ba858563ba53605385b1a281b261a2618261526121b0a9b8a4b8a3b8a1b5ba8586b365b361b3849385638163ba53a65390534391b26121b0823086b963b9a3b8a0b598b386b395b365b391b361b3ba5353b150b1b031
private theorem box27702_13_gram69_checked : box27702_13_gram69.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram67_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram69_run (by decide +kernel)

def box27702_13_gram67 : Tree 12 := .split 14 0xa6b561b565b3534154b1549091403210403121b084b143b150b1b031 3 11 (-100098327937447) box27702_13_gram68 box27702_13_gram69
private theorem box27702_13_gram67_checked : box27702_13_gram67.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram63_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram67_run box27702_13_gram67_left_eq box27702_13_gram67_right_eq box27702_13_gram68_checked box27702_13_gram69_checked

def box27702_13_gram63 : Tree 12 := .split 10 0x856365b365b1618486b361b3849363b998b364b3 1 11 (77190052702837) box27702_13_gram64 box27702_13_gram67
private theorem box27702_13_gram63_checked : box27702_13_gram63.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram63_run box27702_13_gram63_left_eq box27702_13_gram63_right_eq box27702_13_gram64_checked box27702_13_gram67_checked

def box27702_13_gram55 : Tree 12 := .split 2 0x84b143b1 3 11 (-109994842291822) box27702_13_gram56 box27702_13_gram63
private theorem box27702_13_gram55_checked : box27702_13_gram55.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram55_run box27702_13_gram55_left_eq box27702_13_gram55_right_eq box27702_13_gram56_checked box27702_13_gram63_checked

private def box27702_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram54_right.bind (run row27702Orientation.signs 11 0x65b161b954909140403191b361b343b150b1b041b031))).map Grid.toRows)
private def box27702_13_gram70_run0 : Option (Grid 12) := box27702_13_gram70_run0Rows.map Grid.ofRows
private theorem box27702_13_gram70_run0_eq : (box27702_13_gram54_right.bind (run row27702Orientation.signs 11 0x65b161b954909140403191b361b343b150b1b041b031)) = box27702_13_gram70_run0 := by decide +kernel

private theorem box27702_13_gram70_run : box27702_13_gram54_right.bind (run row27702Orientation.signs 11 0x65b161b954909140403191b361b343b150b1b041b031) = box27702_13_gram70_run0 :=
  box27702_13_gram70_run0_eq

private def box27702_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram70_run0 0 0 3 11 (-109994842291822) false).map Grid.toRows)
private def box27702_13_gram70_left : Option (Grid 12) := box27702_13_gram70_leftRows.map Grid.ofRows
private theorem box27702_13_gram70_left_eq : splitChild? row27702Orientation.signs box27702_13_gram70_run0 0 0 3 11 (-109994842291822) false = box27702_13_gram70_left := by decide +kernel

private def box27702_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram70_run0 0 0 3 11 (-109994842291822) true).map Grid.toRows)
private def box27702_13_gram70_right : Option (Grid 12) := box27702_13_gram70_rightRows.map Grid.ofRows
private theorem box27702_13_gram70_right_eq : splitChild? row27702Orientation.signs box27702_13_gram70_run0 0 0 3 11 (-109994842291822) true = box27702_13_gram70_right := by decide +kernel

private def box27702_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram70_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a25332b052903250a4b892b652b6b29665b3534195b092b052b092b6908354b1b261216060b980b4618464b361b38493908363b9a3b880b498b380b3b4938493ba5360b243b150b140b1b031))).map Grid.toRows)
private def box27702_13_gram71_run0 : Option (Grid 12) := box27702_13_gram71_run0Rows.map Grid.ofRows
private theorem box27702_13_gram71_run0_eq : (box27702_13_gram70_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a25332b052903250a4b892b652b6b29665b3534195b092b052b092b6908354b1b261216060b980b4618464b361b38493908363b9a3b880b498b380b3b4938493ba5360b243b150b140b1b031)) = box27702_13_gram71_run0 := by decide +kernel

private def box27702_13_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram71_run0.bind (run row27702Orientation.signs 9 0xb42042a7b263a25332b052903250a4b892b6))).map Grid.toRows)
private def box27702_13_gram71_run32 : Option (Grid 12) := box27702_13_gram71_run32Rows.map Grid.ofRows
private theorem box27702_13_gram71_run32_eq : (box27702_13_gram71_run0.bind (run row27702Orientation.signs 9 0xb42042a7b263a25332b052903250a4b892b6)) = box27702_13_gram71_run32 := by decide +kernel

private theorem box27702_13_gram71_run : box27702_13_gram70_left.bind (run row27702Orientation.signs 41 0xb42042a7b263a25332b052903250a4b892b652b6b29665b3534195b092b052b092b6908354b1b261216060b980b4618464b361b38493908363b9a3b880b498b380b3b4938493ba5360b243b150b140b1b031) = box27702_13_gram71_run32 :=
  run_from_eq row27702Orientation.signs 32 9 0xb42042a7b263a25332b052903250a4b892b652b6b29665b3534195b092b052b092b6908354b1b261216060b980b4618464b361b38493908363b9a3b880b498b380b3b4938493ba5360b243b150b140b1b031 box27702_13_gram71_run0_eq (box27702_13_gram71_run32_eq)

def box27702_13_gram71 : Tree 12 := .close 41 0xb42042a7b263a25332b052903250a4b892b652b6b29665b3534195b092b052b092b6908354b1b261216060b980b4618464b361b38493908363b9a3b880b498b380b3b4938493ba5360b243b150b140b1b031
private theorem box27702_13_gram71_checked : box27702_13_gram71.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram70_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram71_run (by decide +kernel)

private def box27702_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram70_right.bind (run row27702Orientation.signs 5 0x65b3809163b998b391b3))).map Grid.toRows)
private def box27702_13_gram72_run0 : Option (Grid 12) := box27702_13_gram72_run0Rows.map Grid.ofRows
private theorem box27702_13_gram72_run0_eq : (box27702_13_gram70_right.bind (run row27702Orientation.signs 5 0x65b3809163b998b391b3)) = box27702_13_gram72_run0 := by decide +kernel

private theorem box27702_13_gram72_run : box27702_13_gram70_right.bind (run row27702Orientation.signs 5 0x65b3809163b998b391b3) = box27702_13_gram72_run0 :=
  box27702_13_gram72_run0_eq

private def box27702_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram72_run0 0 0 1 11 (96993156943041) false).map Grid.toRows)
private def box27702_13_gram72_left : Option (Grid 12) := box27702_13_gram72_leftRows.map Grid.ofRows
private theorem box27702_13_gram72_left_eq : splitChild? row27702Orientation.signs box27702_13_gram72_run0 0 0 1 11 (96993156943041) false = box27702_13_gram72_left := by decide +kernel

private def box27702_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram72_run0 0 0 1 11 (96993156943041) true).map Grid.toRows)
private def box27702_13_gram72_right : Option (Grid 12) := box27702_13_gram72_rightRows.map Grid.ofRows
private theorem box27702_13_gram72_right_eq : splitChild? row27702Orientation.signs box27702_13_gram72_run0 0 0 1 11 (96993156943041) true = box27702_13_gram72_right := by decide +kernel

private def box27702_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram72_left.bind (run row27702Orientation.signs 4 0xa6b5534184b154b1))).map Grid.toRows)
private def box27702_13_gram73_run0 : Option (Grid 12) := box27702_13_gram73_run0Rows.map Grid.ofRows
private theorem box27702_13_gram73_run0_eq : (box27702_13_gram72_left.bind (run row27702Orientation.signs 4 0xa6b5534184b154b1)) = box27702_13_gram73_run0 := by decide +kernel

private theorem box27702_13_gram73_run : box27702_13_gram72_left.bind (run row27702Orientation.signs 4 0xa6b5534184b154b1) = box27702_13_gram73_run0 :=
  box27702_13_gram73_run0_eq

private def box27702_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram73_run0 0 0 3 11 (-100098327937447) false).map Grid.toRows)
private def box27702_13_gram73_left : Option (Grid 12) := box27702_13_gram73_leftRows.map Grid.ofRows
private theorem box27702_13_gram73_left_eq : splitChild? row27702Orientation.signs box27702_13_gram73_run0 0 0 3 11 (-100098327937447) false = box27702_13_gram73_left := by decide +kernel

private def box27702_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram73_run0 0 0 3 11 (-100098327937447) true).map Grid.toRows)
private def box27702_13_gram73_right : Option (Grid 12) := box27702_13_gram73_rightRows.map Grid.ofRows
private theorem box27702_13_gram73_right_eq : splitChild? row27702Orientation.signs box27702_13_gram73_run0 0 0 3 11 (-100098327937447) true = box27702_13_gram73_right := by decide +kernel

private def box27702_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram73_left.bind (run row27702Orientation.signs 32 0xb42042a7a263a653a2b132b021b065b3b263ba53b26153413210a4b8ba5354b1b4902160618461b384939083608386b963b9a3b8a1b598b364b380b3ba5343b180b1b031))).map Grid.toRows)
private def box27702_13_gram74_run0 : Option (Grid 12) := box27702_13_gram74_run0Rows.map Grid.ofRows
private theorem box27702_13_gram74_run0_eq : (box27702_13_gram73_left.bind (run row27702Orientation.signs 32 0xb42042a7a263a653a2b132b021b065b3b263ba53b26153413210a4b8ba5354b1b4902160618461b384939083608386b963b9a3b8a1b598b364b380b3ba5343b180b1b031)) = box27702_13_gram74_run0 := by decide +kernel

private def box27702_13_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram74_run0.bind (run row27702Orientation.signs 2 0xb42042a7))).map Grid.toRows)
private def box27702_13_gram74_run32 : Option (Grid 12) := box27702_13_gram74_run32Rows.map Grid.ofRows
private theorem box27702_13_gram74_run32_eq : (box27702_13_gram74_run0.bind (run row27702Orientation.signs 2 0xb42042a7)) = box27702_13_gram74_run32 := by decide +kernel

private theorem box27702_13_gram74_run : box27702_13_gram73_left.bind (run row27702Orientation.signs 34 0xb42042a7a263a653a2b132b021b065b3b263ba53b26153413210a4b8ba5354b1b4902160618461b384939083608386b963b9a3b8a1b598b364b380b3ba5343b180b1b031) = box27702_13_gram74_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0xb42042a7a263a653a2b132b021b065b3b263ba53b26153413210a4b8ba5354b1b4902160618461b384939083608386b963b9a3b8a1b598b364b380b3ba5343b180b1b031 box27702_13_gram74_run0_eq (box27702_13_gram74_run32_eq)

def box27702_13_gram74 : Tree 12 := .close 34 0xb42042a7a263a653a2b132b021b065b3b263ba53b26153413210a4b8ba5354b1b4902160618461b384939083608386b963b9a3b8a1b598b364b380b3ba5343b180b1b031
private theorem box27702_13_gram74_checked : box27702_13_gram74.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram73_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram74_run (by decide +kernel)

private def box27702_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram73_right.bind (run row27702Orientation.signs 32 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0a29592b681b3816352b1b26121b08230a4b886b361b38493b261526121b063b9a9b861b598b395b365b361b3ba5353b1b031))).map Grid.toRows)
private def box27702_13_gram75_run0 : Option (Grid 12) := box27702_13_gram75_run0Rows.map Grid.ofRows
private theorem box27702_13_gram75_run0_eq : (box27702_13_gram73_right.bind (run row27702Orientation.signs 32 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0a29592b681b3816352b1b26121b08230a4b886b361b38493b261526121b063b9a9b861b598b395b365b361b3ba5353b1b031)) = box27702_13_gram75_run0 := by decide +kernel

private def box27702_13_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram75_run0.bind (run row27702Orientation.signs 5 0xb26121b0b26121b0b261))).map Grid.toRows)
private def box27702_13_gram75_run32 : Option (Grid 12) := box27702_13_gram75_run32Rows.map Grid.ofRows
private theorem box27702_13_gram75_run32_eq : (box27702_13_gram75_run0.bind (run row27702Orientation.signs 5 0xb26121b0b26121b0b261)) = box27702_13_gram75_run32 := by decide +kernel

private theorem box27702_13_gram75_run : box27702_13_gram73_right.bind (run row27702Orientation.signs 37 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0a29592b681b3816352b1b26121b08230a4b886b361b38493b261526121b063b9a9b861b598b395b365b361b3ba5353b1b031) = box27702_13_gram75_run32 :=
  run_from_eq row27702Orientation.signs 32 5 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0a29592b681b3816352b1b26121b08230a4b886b361b38493b261526121b063b9a9b861b598b395b365b361b3ba5353b1b031 box27702_13_gram75_run0_eq (box27702_13_gram75_run32_eq)

private def box27702_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram75_run32 0 0 1 11 (92042380882990) false).map Grid.toRows)
private def box27702_13_gram75_left : Option (Grid 12) := box27702_13_gram75_leftRows.map Grid.ofRows
private theorem box27702_13_gram75_left_eq : splitChild? row27702Orientation.signs box27702_13_gram75_run32 0 0 1 11 (92042380882990) false = box27702_13_gram75_left := by decide +kernel

private def box27702_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram75_run32 0 0 1 11 (92042380882990) true).map Grid.toRows)
private def box27702_13_gram75_right : Option (Grid 12) := box27702_13_gram75_rightRows.map Grid.ofRows
private theorem box27702_13_gram75_right_eq : splitChild? row27702Orientation.signs box27702_13_gram75_run32 0 0 1 11 (92042380882990) true = box27702_13_gram75_right := by decide +kernel

private def box27702_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram75_left.bind (run row27702Orientation.signs 32 0x82a5a295a274a47285b1a2b182b152b1ba81b261924142b021b0a9b8a4b842a7a1b5ba8595b385b391b381b361b38563a25385b153b152b1b2613261b03121b03210))).map Grid.toRows)
private def box27702_13_gram76_run0 : Option (Grid 12) := box27702_13_gram76_run0Rows.map Grid.ofRows
private theorem box27702_13_gram76_run0_eq : (box27702_13_gram75_left.bind (run row27702Orientation.signs 32 0x82a5a295a274a47285b1a2b182b152b1ba81b261924142b021b0a9b8a4b842a7a1b5ba8595b385b391b381b361b38563a25385b153b152b1b2613261b03121b03210)) = box27702_13_gram76_run0 := by decide +kernel

private def box27702_13_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram76_run0.bind (run row27702Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box27702_13_gram76_run32 : Option (Grid 12) := box27702_13_gram76_run32Rows.map Grid.ofRows
private theorem box27702_13_gram76_run32_eq : (box27702_13_gram76_run0.bind (run row27702Orientation.signs 1 0x82a5)) = box27702_13_gram76_run32 := by decide +kernel

private theorem box27702_13_gram76_run : box27702_13_gram75_left.bind (run row27702Orientation.signs 33 0x82a5a295a274a47285b1a2b182b152b1ba81b261924142b021b0a9b8a4b842a7a1b5ba8595b385b391b381b361b38563a25385b153b152b1b2613261b03121b03210) = box27702_13_gram76_run32 :=
  run_from_eq row27702Orientation.signs 32 1 0x82a5a295a274a47285b1a2b182b152b1ba81b261924142b021b0a9b8a4b842a7a1b5ba8595b385b391b381b361b38563a25385b153b152b1b2613261b03121b03210 box27702_13_gram76_run0_eq (box27702_13_gram76_run32_eq)

def box27702_13_gram76 : Tree 12 := .close 33 0x82a5a295a274a47285b1a2b182b152b1ba81b261924142b021b0a9b8a4b842a7a1b5ba8595b385b391b381b361b38563a25385b153b152b1b2613261b03121b03210
private theorem box27702_13_gram76_checked : box27702_13_gram76.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram75_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram76_run (by decide +kernel)

private def box27702_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram75_right.bind (run row27702Orientation.signs 24 0xb42042a7a274a472a281b261826142b021b0a4b842a7a1b5a29581b361b3b4938493ba5353b143b182b152b1ba81b031))).map Grid.toRows)
private def box27702_13_gram77_run0 : Option (Grid 12) := box27702_13_gram77_run0Rows.map Grid.ofRows
private theorem box27702_13_gram77_run0_eq : (box27702_13_gram75_right.bind (run row27702Orientation.signs 24 0xb42042a7a274a472a281b261826142b021b0a4b842a7a1b5a29581b361b3b4938493ba5353b143b182b152b1ba81b031)) = box27702_13_gram77_run0 := by decide +kernel

private theorem box27702_13_gram77_run : box27702_13_gram75_right.bind (run row27702Orientation.signs 24 0xb42042a7a274a472a281b261826142b021b0a4b842a7a1b5a29581b361b3b4938493ba5353b143b182b152b1ba81b031) = box27702_13_gram77_run0 :=
  box27702_13_gram77_run0_eq

def box27702_13_gram77 : Tree 12 := .close 24 0xb42042a7a274a472a281b261826142b021b0a4b842a7a1b5a29581b361b3b4938493ba5353b143b182b152b1ba81b031
private theorem box27702_13_gram77_checked : box27702_13_gram77.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram75_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram77_run (by decide +kernel)

def box27702_13_gram75 : Tree 12 := .split 37 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0a29592b681b3816352b1b26121b08230a4b886b361b38493b261526121b063b9a9b861b598b395b365b361b3ba5353b1b031 1 11 (92042380882990) box27702_13_gram76 box27702_13_gram77
private theorem box27702_13_gram75_checked : box27702_13_gram75.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram73_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram75_run box27702_13_gram75_left_eq box27702_13_gram75_right_eq box27702_13_gram76_checked box27702_13_gram77_checked

def box27702_13_gram73 : Tree 12 := .split 4 0xa6b5534184b154b1 3 11 (-100098327937447) box27702_13_gram74 box27702_13_gram75
private theorem box27702_13_gram73_checked : box27702_13_gram73.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram72_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram73_run box27702_13_gram73_left_eq box27702_13_gram73_right_eq box27702_13_gram74_checked box27702_13_gram75_checked

private def box27702_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram72_right.bind (run row27702Orientation.signs 32 0xb263321021b0b263321021b0b263b26121b03210b26121b0b26121b0b26121b0b261534121b054b1b26121b08230a3b8a6b5a1b5618464b361b3b493849384b143b1ba81b041b031))).map Grid.toRows)
private def box27702_13_gram78_run0 : Option (Grid 12) := box27702_13_gram78_run0Rows.map Grid.ofRows
private theorem box27702_13_gram78_run0_eq : (box27702_13_gram72_right.bind (run row27702Orientation.signs 32 0xb263321021b0b263321021b0b263b26121b03210b26121b0b26121b0b26121b0b261534121b054b1b26121b08230a3b8a6b5a1b5618464b361b3b493849384b143b1ba81b041b031)) = box27702_13_gram78_run0 := by decide +kernel

private def box27702_13_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram78_run0.bind (run row27702Orientation.signs 4 0xb263321021b0b263))).map Grid.toRows)
private def box27702_13_gram78_run32 : Option (Grid 12) := box27702_13_gram78_run32Rows.map Grid.ofRows
private theorem box27702_13_gram78_run32_eq : (box27702_13_gram78_run0.bind (run row27702Orientation.signs 4 0xb263321021b0b263)) = box27702_13_gram78_run32 := by decide +kernel

private theorem box27702_13_gram78_run : box27702_13_gram72_right.bind (run row27702Orientation.signs 36 0xb263321021b0b263321021b0b263b26121b03210b26121b0b26121b0b26121b0b261534121b054b1b26121b08230a3b8a6b5a1b5618464b361b3b493849384b143b1ba81b041b031) = box27702_13_gram78_run32 :=
  run_from_eq row27702Orientation.signs 32 4 0xb263321021b0b263321021b0b263b26121b03210b26121b0b26121b0b26121b0b261534121b054b1b26121b08230a3b8a6b5a1b5618464b361b3b493849384b143b1ba81b041b031 box27702_13_gram78_run0_eq (box27702_13_gram78_run32_eq)

private def box27702_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram78_run32 0 0 3 11 (-100098327937447) false).map Grid.toRows)
private def box27702_13_gram78_left : Option (Grid 12) := box27702_13_gram78_leftRows.map Grid.ofRows
private theorem box27702_13_gram78_left_eq : splitChild? row27702Orientation.signs box27702_13_gram78_run32 0 0 3 11 (-100098327937447) false = box27702_13_gram78_left := by decide +kernel

private def box27702_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram78_run32 0 0 3 11 (-100098327937447) true).map Grid.toRows)
private def box27702_13_gram78_right : Option (Grid 12) := box27702_13_gram78_rightRows.map Grid.ofRows
private theorem box27702_13_gram78_right_eq : splitChild? row27702Orientation.signs box27702_13_gram78_run32 0 0 3 11 (-100098327937447) true = box27702_13_gram78_right := by decide +kernel

private def box27702_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram78_left.bind (run row27702Orientation.signs 32 0x328682a532a5a27485b352a3a26382635263a653a472a29182618541534152b042b032b021b0914086b963b9a9b8a4b8a3b892b6a1b598b365b384b391b390b3b4938493b263ba5354b143b132b140b1b431b03121b0))).map Grid.toRows)
private def box27702_13_gram79_run0 : Option (Grid 12) := box27702_13_gram79_run0Rows.map Grid.ofRows
private theorem box27702_13_gram79_run0_eq : (box27702_13_gram78_left.bind (run row27702Orientation.signs 32 0x328682a532a5a27485b352a3a26382635263a653a472a29182618541534152b042b032b021b0914086b963b9a9b8a4b8a3b892b6a1b598b365b384b391b390b3b4938493b263ba5354b143b132b140b1b431b03121b0)) = box27702_13_gram79_run0 := by decide +kernel

private def box27702_13_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram79_run0.bind (run row27702Orientation.signs 11 0x328682a532a5a27485b352a3a26382635263a653a472))).map Grid.toRows)
private def box27702_13_gram79_run32 : Option (Grid 12) := box27702_13_gram79_run32Rows.map Grid.ofRows
private theorem box27702_13_gram79_run32_eq : (box27702_13_gram79_run0.bind (run row27702Orientation.signs 11 0x328682a532a5a27485b352a3a26382635263a653a472)) = box27702_13_gram79_run32 := by decide +kernel

private theorem box27702_13_gram79_run : box27702_13_gram78_left.bind (run row27702Orientation.signs 43 0x328682a532a5a27485b352a3a26382635263a653a472a29182618541534152b042b032b021b0914086b963b9a9b8a4b8a3b892b6a1b598b365b384b391b390b3b4938493b263ba5354b143b132b140b1b431b03121b0) = box27702_13_gram79_run32 :=
  run_from_eq row27702Orientation.signs 32 11 0x328682a532a5a27485b352a3a26382635263a653a472a29182618541534152b042b032b021b0914086b963b9a9b8a4b8a3b892b6a1b598b365b384b391b390b3b4938493b263ba5354b143b132b140b1b431b03121b0 box27702_13_gram79_run0_eq (box27702_13_gram79_run32_eq)

def box27702_13_gram79 : Tree 12 := .close 43 0x328682a532a5a27485b352a3a26382635263a653a472a29182618541534152b042b032b021b0914086b963b9a9b8a4b8a3b892b6a1b598b365b384b391b390b3b4938493b263ba5354b143b132b140b1b431b03121b0
private theorem box27702_13_gram79_checked : box27702_13_gram79.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram78_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram79_run (by decide +kernel)

private def box27702_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram78_right.bind (run row27702Orientation.signs 32 0xa472a2b1ba2142b021b0b24042a7a274a263ba53a653a672a4727642a2b16451534142b032b021b0a4b842a761b38493b263a263a65354b1a2b132b063b9a4b898b365b364b3b493b263ba5332b0))).map Grid.toRows)
private def box27702_13_gram80_run0 : Option (Grid 12) := box27702_13_gram80_run0Rows.map Grid.ofRows
private theorem box27702_13_gram80_run0_eq : (box27702_13_gram78_right.bind (run row27702Orientation.signs 32 0xa472a2b1ba2142b021b0b24042a7a274a263ba53a653a672a4727642a2b16451534142b032b021b0a4b842a761b38493b263a263a65354b1a2b132b063b9a4b898b365b364b3b493b263ba5332b0)) = box27702_13_gram80_run0 := by decide +kernel

private def box27702_13_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram80_run0.bind (run row27702Orientation.signs 7 0xa472a2b1ba2142b021b0b24042a7))).map Grid.toRows)
private def box27702_13_gram80_run32 : Option (Grid 12) := box27702_13_gram80_run32Rows.map Grid.ofRows
private theorem box27702_13_gram80_run32_eq : (box27702_13_gram80_run0.bind (run row27702Orientation.signs 7 0xa472a2b1ba2142b021b0b24042a7)) = box27702_13_gram80_run32 := by decide +kernel

private theorem box27702_13_gram80_run : box27702_13_gram78_right.bind (run row27702Orientation.signs 39 0xa472a2b1ba2142b021b0b24042a7a274a263ba53a653a672a4727642a2b16451534142b032b021b0a4b842a761b38493b263a263a65354b1a2b132b063b9a4b898b365b364b3b493b263ba5332b0) = box27702_13_gram80_run32 :=
  run_from_eq row27702Orientation.signs 32 7 0xa472a2b1ba2142b021b0b24042a7a274a263ba53a653a672a4727642a2b16451534142b032b021b0a4b842a761b38493b263a263a65354b1a2b132b063b9a4b898b365b364b3b493b263ba5332b0 box27702_13_gram80_run0_eq (box27702_13_gram80_run32_eq)

def box27702_13_gram80 : Tree 12 := .close 39 0xa472a2b1ba2142b021b0b24042a7a274a263ba53a653a672a4727642a2b16451534142b032b021b0a4b842a761b38493b263a263a65354b1a2b132b063b9a4b898b365b364b3b493b263ba5332b0
private theorem box27702_13_gram80_checked : box27702_13_gram80.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram78_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram80_run (by decide +kernel)

def box27702_13_gram78 : Tree 12 := .split 36 0xb263321021b0b263321021b0b263b26121b03210b26121b0b26121b0b26121b0b261534121b054b1b26121b08230a3b8a6b5a1b5618464b361b3b493849384b143b1ba81b041b031 3 11 (-100098327937447) box27702_13_gram79 box27702_13_gram80
private theorem box27702_13_gram78_checked : box27702_13_gram78.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram72_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram78_run box27702_13_gram78_left_eq box27702_13_gram78_right_eq box27702_13_gram79_checked box27702_13_gram80_checked

def box27702_13_gram72 : Tree 12 := .split 5 0x65b3809163b998b391b3 1 11 (96993156943041) box27702_13_gram73 box27702_13_gram78
private theorem box27702_13_gram72_checked : box27702_13_gram72.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram70_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram72_run box27702_13_gram72_left_eq box27702_13_gram72_right_eq box27702_13_gram73_checked box27702_13_gram78_checked

def box27702_13_gram70 : Tree 12 := .split 11 0x65b161b954909140403191b361b343b150b1b041b031 3 11 (-109994842291822) box27702_13_gram71 box27702_13_gram72
private theorem box27702_13_gram70_checked : box27702_13_gram70.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram70_run box27702_13_gram70_left_eq box27702_13_gram70_right_eq box27702_13_gram71_checked box27702_13_gram72_checked

def box27702_13_gram54 : Tree 12 := .split 3 0xa3b8a1b5ba53 1 11 (87091604822939) box27702_13_gram55 box27702_13_gram70
theorem box27702_13_gram54_checked : box27702_13_gram54.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram53_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram54_run box27702_13_gram54_left_eq box27702_13_gram54_right_eq box27702_13_gram55_checked box27702_13_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
