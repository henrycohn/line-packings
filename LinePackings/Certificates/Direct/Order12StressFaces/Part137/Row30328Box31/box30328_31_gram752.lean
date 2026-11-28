module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram726_right.bind (run row30328Orientation.signs 2 0xa0737250))).map Grid.toRows)
private def box30328_31_gram752_run0 : Option (Grid 12) := box30328_31_gram752_run0Rows.map Grid.ofRows
private theorem box30328_31_gram752_run0_eq : (box30328_31_gram726_right.bind (run row30328Orientation.signs 2 0xa0737250)) = box30328_31_gram752_run0 := by decide +kernel

private theorem box30328_31_gram752_run : box30328_31_gram726_right.bind (run row30328Orientation.signs 2 0xa0737250) = box30328_31_gram752_run0 :=
  box30328_31_gram752_run0_eq

private def box30328_31_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram752_run0 0 0 5 7 (-150627160340864) false).map Grid.toRows)
private def box30328_31_gram752_left : Option (Grid 12) := box30328_31_gram752_leftRows.map Grid.ofRows
private theorem box30328_31_gram752_left_eq : splitChild? row30328Orientation.signs box30328_31_gram752_run0 0 0 5 7 (-150627160340864) false = box30328_31_gram752_left := by decide +kernel

private def box30328_31_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram752_run0 0 0 5 7 (-150627160340864) true).map Grid.toRows)
private def box30328_31_gram752_right : Option (Grid 12) := box30328_31_gram752_rightRows.map Grid.ofRows
private theorem box30328_31_gram752_right_eq : splitChild? row30328Orientation.signs box30328_31_gram752_run0 0 0 5 7 (-150627160340864) true = box30328_31_gram752_right := by decide +kernel

private def box30328_31_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram752_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram753_run0 : Option (Grid 12) := box30328_31_gram753_run0Rows.map Grid.ofRows
private theorem box30328_31_gram753_run0_eq : (box30328_31_gram752_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram753_run0 := by decide +kernel

private theorem box30328_31_gram753_run : box30328_31_gram752_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram753_run0 :=
  box30328_31_gram753_run0_eq

def box30328_31_gram753 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram753_checked : box30328_31_gram753.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram752_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram753_run (by decide +kernel)

private def box30328_31_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram752_right.bind (run row30328Orientation.signs 32 0x82b6a085867580736582805287b082a08730a820652060b8a8b7658782b680738672805287b082a0873082b6a2b580738672805287b0b2a082a0873082b6a2b5a0b580738672805287b0b2a082a08730b0a782b6a2b5a0b5b0a58073805287b086a0b2a082a0b0a782b6a2b5a0b5805286a0b2a082a0a8b7807387b080a2a672b0a782b6a2b5a0b586a0b2a0a8b7b0a7a2b58073a853a672607287b072b5b0a5b2a0a370a0b5b0a5ba75b0755370))).map Grid.toRows)
private def box30328_31_gram754_run0 : Option (Grid 12) := box30328_31_gram754_run0Rows.map Grid.ofRows
private theorem box30328_31_gram754_run0_eq : (box30328_31_gram752_right.bind (run row30328Orientation.signs 32 0x82b6a085867580736582805287b082a08730a820652060b8a8b7658782b680738672805287b082a0873082b6a2b580738672805287b0b2a082a0873082b6a2b5a0b580738672805287b0b2a082a08730b0a782b6a2b5a0b5b0a58073805287b086a0b2a082a0b0a782b6a2b5a0b5805286a0b2a082a0a8b7807387b080a2a672b0a782b6a2b5a0b586a0b2a0a8b7b0a7a2b58073a853a672607287b072b5b0a5b2a0a370a0b5b0a5ba75b0755370)) = box30328_31_gram754_run0 := by decide +kernel

private def box30328_31_gram754_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram754_run0.bind (run row30328Orientation.signs 32 0x82b6a085867580736582805287b082a08730a820652060b8a8b7658782b680738672805287b082a0873082b6a2b580738672805287b0b2a082a0873082b6a2b5a0b580738672805287b0b2a082a08730b0a782b6a2b5a0b5b0a58073805287b086a0b2a082a0b0a782b6a2b5a0b5))).map Grid.toRows)
private def box30328_31_gram754_run32 : Option (Grid 12) := box30328_31_gram754_run32Rows.map Grid.ofRows
private theorem box30328_31_gram754_run32_eq : (box30328_31_gram754_run0.bind (run row30328Orientation.signs 32 0x82b6a085867580736582805287b082a08730a820652060b8a8b7658782b680738672805287b082a0873082b6a2b580738672805287b0b2a082a0873082b6a2b5a0b580738672805287b0b2a082a08730b0a782b6a2b5a0b5b0a58073805287b086a0b2a082a0b0a782b6a2b5a0b5)) = box30328_31_gram754_run32 := by decide +kernel

private def box30328_31_gram754_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram754_run32.bind (run row30328Orientation.signs 23 0x82b6a085867580736582805287b082a08730a820652060b8a8b7658782b680738672805287b082a0873082b6a2b5))).map Grid.toRows)
private def box30328_31_gram754_run64 : Option (Grid 12) := box30328_31_gram754_run64Rows.map Grid.ofRows
private theorem box30328_31_gram754_run64_eq : (box30328_31_gram754_run32.bind (run row30328Orientation.signs 23 0x82b6a085867580736582805287b082a08730a820652060b8a8b7658782b680738672805287b082a0873082b6a2b5)) = box30328_31_gram754_run64 := by decide +kernel

private theorem box30328_31_gram754_run : box30328_31_gram752_right.bind (run row30328Orientation.signs 87 0x82b6a085867580736582805287b082a08730a820652060b8a8b7658782b680738672805287b082a0873082b6a2b580738672805287b0b2a082a0873082b6a2b5a0b580738672805287b0b2a082a08730b0a782b6a2b5a0b5b0a58073805287b086a0b2a082a0b0a782b6a2b5a0b5805286a0b2a082a0a8b7807387b080a2a672b0a782b6a2b5a0b586a0b2a0a8b7b0a7a2b58073a853a672607287b072b5b0a5b2a0a370a0b5b0a5ba75b0755370) = box30328_31_gram754_run64 :=
  run_from_eq row30328Orientation.signs 32 55 0x82b6a085867580736582805287b082a08730a820652060b8a8b7658782b680738672805287b082a0873082b6a2b580738672805287b0b2a082a0873082b6a2b5a0b580738672805287b0b2a082a08730b0a782b6a2b5a0b5b0a58073805287b086a0b2a082a0b0a782b6a2b5a0b5805286a0b2a082a0a8b7807387b080a2a672b0a782b6a2b5a0b586a0b2a0a8b7b0a7a2b58073a853a672607287b072b5b0a5b2a0a370a0b5b0a5ba75b0755370 box30328_31_gram754_run0_eq (run_from_eq row30328Orientation.signs 32 23 0x82b6a085867580736582805287b082a08730a820652060b8a8b7658782b680738672805287b082a0873082b6a2b580738672805287b0b2a082a0873082b6a2b5a0b580738672805287b0b2a082a08730b0a782b6a2b5a0b5b0a58073805287b086a0b2a082a0b0a782b6a2b5a0b5 box30328_31_gram754_run32_eq (box30328_31_gram754_run64_eq))

private def box30328_31_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram754_run64 0 0 0 5 (198494310554348) false).map Grid.toRows)
private def box30328_31_gram754_left : Option (Grid 12) := box30328_31_gram754_leftRows.map Grid.ofRows
private theorem box30328_31_gram754_left_eq : splitChild? row30328Orientation.signs box30328_31_gram754_run64 0 0 0 5 (198494310554348) false = box30328_31_gram754_left := by decide +kernel

private def box30328_31_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram754_run64 0 0 0 5 (198494310554348) true).map Grid.toRows)
private def box30328_31_gram754_right : Option (Grid 12) := box30328_31_gram754_rightRows.map Grid.ofRows
private theorem box30328_31_gram754_right_eq : splitChild? row30328Orientation.signs box30328_31_gram754_run64 0 0 0 5 (198494310554348) true = box30328_31_gram754_right := by decide +kernel

private def box30328_31_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram754_left.bind (run row30328Orientation.signs 3 0xa850a8208520))).map Grid.toRows)
private def box30328_31_gram755_run0 : Option (Grid 12) := box30328_31_gram755_run0Rows.map Grid.ofRows
private theorem box30328_31_gram755_run0_eq : (box30328_31_gram754_left.bind (run row30328Orientation.signs 3 0xa850a8208520)) = box30328_31_gram755_run0 := by decide +kernel

private theorem box30328_31_gram755_run : box30328_31_gram754_left.bind (run row30328Orientation.signs 3 0xa850a8208520) = box30328_31_gram755_run0 :=
  box30328_31_gram755_run0_eq

def box30328_31_gram755 : Tree 12 := .close 3 0xa850a8208520
private theorem box30328_31_gram755_checked : box30328_31_gram755.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram754_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram755_run (by decide +kernel)

private def box30328_31_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram754_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram756_run0 : Option (Grid 12) := box30328_31_gram756_run0Rows.map Grid.ofRows
private theorem box30328_31_gram756_run0_eq : (box30328_31_gram754_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram756_run0 := by decide +kernel

private theorem box30328_31_gram756_run : box30328_31_gram754_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram756_run0 :=
  box30328_31_gram756_run0_eq

def box30328_31_gram756 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram756_checked : box30328_31_gram756.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram754_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram756_run (by decide +kernel)

def box30328_31_gram754 : Tree 12 := .split 87 0x82b6a085867580736582805287b082a08730a820652060b8a8b7658782b680738672805287b082a0873082b6a2b580738672805287b0b2a082a0873082b6a2b5a0b580738672805287b0b2a082a08730b0a782b6a2b5a0b5b0a58073805287b086a0b2a082a0b0a782b6a2b5a0b5805286a0b2a082a0a8b7807387b080a2a672b0a782b6a2b5a0b586a0b2a0a8b7b0a7a2b58073a853a672607287b072b5b0a5b2a0a370a0b5b0a5ba75b0755370 0 5 (198494310554348) box30328_31_gram755 box30328_31_gram756
private theorem box30328_31_gram754_checked : box30328_31_gram754.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram752_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram754_run box30328_31_gram754_left_eq box30328_31_gram754_right_eq box30328_31_gram755_checked box30328_31_gram756_checked

def box30328_31_gram752 : Tree 12 := .split 2 0xa0737250 5 7 (-150627160340864) box30328_31_gram753 box30328_31_gram754
theorem box30328_31_gram752_checked : box30328_31_gram752.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram726_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram752_run box30328_31_gram752_left_eq box30328_31_gram752_right_eq box30328_31_gram753_checked box30328_31_gram754_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
