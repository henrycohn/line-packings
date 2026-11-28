module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram484_left.bind (run row17503Orientation.signs 8 0x91a482a5a285a98082a5a285904182a5a28591a4408184a5))).map Grid.toRows)
private def box17503_8_gram485_run0 : Option (Grid 11) := box17503_8_gram485_run0Rows.map Grid.ofRows
private theorem box17503_8_gram485_run0_eq : (box17503_8_gram484_left.bind (run row17503Orientation.signs 8 0x91a482a5a285a98082a5a285904182a5a28591a4408184a5)) = box17503_8_gram485_run0 := by decide +kernel

private def box17503_8_gram485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram485_run0.bind (run row17503Orientation.signs 4 0x91a482a5a285a980))).map Grid.toRows)
private def box17503_8_gram485_run8 : Option (Grid 11) := box17503_8_gram485_run8Rows.map Grid.ofRows
private theorem box17503_8_gram485_run8_eq : (box17503_8_gram485_run0.bind (run row17503Orientation.signs 4 0x91a482a5a285a980)) = box17503_8_gram485_run8 := by decide +kernel

private theorem box17503_8_gram485_run : box17503_8_gram484_left.bind (run row17503Orientation.signs 12 0x91a482a5a285a98082a5a285904182a5a28591a4408184a5) = box17503_8_gram485_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x91a482a5a285a98082a5a285904182a5a28591a4408184a5 box17503_8_gram485_run0_eq (box17503_8_gram485_run8_eq)

private def box17503_8_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram485_run8 0 0 1 8 (51238083071855) false).map Grid.toRows)
private def box17503_8_gram485_left : Option (Grid 11) := box17503_8_gram485_leftRows.map Grid.ofRows
private theorem box17503_8_gram485_left_eq : splitChild? row17503Orientation.signs box17503_8_gram485_run8 0 0 1 8 (51238083071855) false = box17503_8_gram485_left := by decide +kernel

private def box17503_8_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram485_run8 0 0 1 8 (51238083071855) true).map Grid.toRows)
private def box17503_8_gram485_right : Option (Grid 11) := box17503_8_gram485_rightRows.map Grid.ofRows
private theorem box17503_8_gram485_right_eq : splitChild? row17503Orientation.signs box17503_8_gram485_run8 0 0 1 8 (51238083071855) true = box17503_8_gram485_right := by decide +kernel

private def box17503_8_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram485_left.bind (run row17503Orientation.signs 8 0x4031a9804310403161204310321043817281908170814081904187312180))).map Grid.toRows)
private def box17503_8_gram486_run0 : Option (Grid 11) := box17503_8_gram486_run0Rows.map Grid.ofRows
private theorem box17503_8_gram486_run0_eq : (box17503_8_gram485_left.bind (run row17503Orientation.signs 8 0x4031a9804310403161204310321043817281908170814081904187312180)) = box17503_8_gram486_run0 := by decide +kernel

private def box17503_8_gram486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram486_run0.bind (run row17503Orientation.signs 7 0x4031a98043104031612043103210))).map Grid.toRows)
private def box17503_8_gram486_run8 : Option (Grid 11) := box17503_8_gram486_run8Rows.map Grid.ofRows
private theorem box17503_8_gram486_run8_eq : (box17503_8_gram486_run0.bind (run row17503Orientation.signs 7 0x4031a98043104031612043103210)) = box17503_8_gram486_run8 := by decide +kernel

private theorem box17503_8_gram486_run : box17503_8_gram485_left.bind (run row17503Orientation.signs 15 0x4031a9804310403161204310321043817281908170814081904187312180) = box17503_8_gram486_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x4031a9804310403161204310321043817281908170814081904187312180 box17503_8_gram486_run0_eq (box17503_8_gram486_run8_eq)

private def box17503_8_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram486_run8 0 0 1 10 (172840822932959) false).map Grid.toRows)
private def box17503_8_gram486_left : Option (Grid 11) := box17503_8_gram486_leftRows.map Grid.ofRows
private theorem box17503_8_gram486_left_eq : splitChild? row17503Orientation.signs box17503_8_gram486_run8 0 0 1 10 (172840822932959) false = box17503_8_gram486_left := by decide +kernel

private def box17503_8_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram486_run8 0 0 1 10 (172840822932959) true).map Grid.toRows)
private def box17503_8_gram486_right : Option (Grid 11) := box17503_8_gram486_rightRows.map Grid.ofRows
private theorem box17503_8_gram486_right_eq : splitChild? row17503Orientation.signs box17503_8_gram486_run8 0 0 1 10 (172840822932959) true = box17503_8_gram486_right := by decide +kernel

private def box17503_8_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram486_left.bind (run row17503Orientation.signs 8 0x86719781908191a48431431092a1a07140314310))).map Grid.toRows)
private def box17503_8_gram487_run0 : Option (Grid 11) := box17503_8_gram487_run0Rows.map Grid.ofRows
private theorem box17503_8_gram487_run0_eq : (box17503_8_gram486_left.bind (run row17503Orientation.signs 8 0x86719781908191a48431431092a1a07140314310)) = box17503_8_gram487_run0 := by decide +kernel

private def box17503_8_gram487_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram487_run0.bind (run row17503Orientation.signs 2 0x86719781))).map Grid.toRows)
private def box17503_8_gram487_run8 : Option (Grid 11) := box17503_8_gram487_run8Rows.map Grid.ofRows
private theorem box17503_8_gram487_run8_eq : (box17503_8_gram487_run0.bind (run row17503Orientation.signs 2 0x86719781)) = box17503_8_gram487_run8 := by decide +kernel

private theorem box17503_8_gram487_run : box17503_8_gram486_left.bind (run row17503Orientation.signs 10 0x86719781908191a48431431092a1a07140314310) = box17503_8_gram487_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x86719781908191a48431431092a1a07140314310 box17503_8_gram487_run0_eq (box17503_8_gram487_run8_eq)

private def box17503_8_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram487_run8 0 0 8 10 (-172840822932960) false).map Grid.toRows)
private def box17503_8_gram487_left : Option (Grid 11) := box17503_8_gram487_leftRows.map Grid.ofRows
private theorem box17503_8_gram487_left_eq : splitChild? row17503Orientation.signs box17503_8_gram487_run8 0 0 8 10 (-172840822932960) false = box17503_8_gram487_left := by decide +kernel

private def box17503_8_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram487_run8 0 0 8 10 (-172840822932960) true).map Grid.toRows)
private def box17503_8_gram487_right : Option (Grid 11) := box17503_8_gram487_rightRows.map Grid.ofRows
private theorem box17503_8_gram487_right_eq : splitChild? row17503Orientation.signs box17503_8_gram487_run8 0 0 8 10 (-172840822932960) true = box17503_8_gram487_right := by decide +kernel

private def box17503_8_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram487_left.bind (run row17503Orientation.signs 8 0x8420429682a5a285928182406420429660844081867184a04280642042966194a084608442814081927184a0421064a991a891a4408184a0a980))).map Grid.toRows)
private def box17503_8_gram488_run0 : Option (Grid 11) := box17503_8_gram488_run0Rows.map Grid.ofRows
private theorem box17503_8_gram488_run0_eq : (box17503_8_gram487_left.bind (run row17503Orientation.signs 8 0x8420429682a5a285928182406420429660844081867184a04280642042966194a084608442814081927184a0421064a991a891a4408184a0a980)) = box17503_8_gram488_run0 := by decide +kernel

private def box17503_8_gram488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram488_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a285928182406420429660844081867184a04280642042966194a0846084428140819271))).map Grid.toRows)
private def box17503_8_gram488_run8 : Option (Grid 11) := box17503_8_gram488_run8Rows.map Grid.ofRows
private theorem box17503_8_gram488_run8_eq : (box17503_8_gram488_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a285928182406420429660844081867184a04280642042966194a0846084428140819271)) = box17503_8_gram488_run8 := by decide +kernel

private def box17503_8_gram488_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram488_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a285928182406420429660844081867184a04280))).map Grid.toRows)
private def box17503_8_gram488_run16 : Option (Grid 11) := box17503_8_gram488_run16Rows.map Grid.ofRows
private theorem box17503_8_gram488_run16_eq : (box17503_8_gram488_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a285928182406420429660844081867184a04280)) = box17503_8_gram488_run16 := by decide +kernel

private def box17503_8_gram488_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram488_run16.bind (run row17503Orientation.signs 5 0x8420429682a5a2859281))).map Grid.toRows)
private def box17503_8_gram488_run24 : Option (Grid 11) := box17503_8_gram488_run24Rows.map Grid.ofRows
private theorem box17503_8_gram488_run24_eq : (box17503_8_gram488_run16.bind (run row17503Orientation.signs 5 0x8420429682a5a2859281)) = box17503_8_gram488_run24 := by decide +kernel

private theorem box17503_8_gram488_run : box17503_8_gram487_left.bind (run row17503Orientation.signs 29 0x8420429682a5a285928182406420429660844081867184a04280642042966194a084608442814081927184a0421064a991a891a4408184a0a980) = box17503_8_gram488_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8420429682a5a285928182406420429660844081867184a04280642042966194a084608442814081927184a0421064a991a891a4408184a0a980 box17503_8_gram488_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8420429682a5a285928182406420429660844081867184a04280642042966194a0846084428140819271 box17503_8_gram488_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8420429682a5a285928182406420429660844081867184a04280 box17503_8_gram488_run16_eq (box17503_8_gram488_run24_eq)))

def box17503_8_gram488 : Tree 11 := .close 29 0x8420429682a5a285928182406420429660844081867184a04280642042966194a084608442814081927184a0421064a991a891a4408184a0a980
private theorem box17503_8_gram488_checked : box17503_8_gram488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram487_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram488_run (by decide +kernel)

private def box17503_8_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram487_right.bind (run row17503Orientation.signs 2 0x86716194))).map Grid.toRows)
private def box17503_8_gram489_run0 : Option (Grid 11) := box17503_8_gram489_run0Rows.map Grid.ofRows
private theorem box17503_8_gram489_run0_eq : (box17503_8_gram487_right.bind (run row17503Orientation.signs 2 0x86716194)) = box17503_8_gram489_run0 := by decide +kernel

private theorem box17503_8_gram489_run : box17503_8_gram487_right.bind (run row17503Orientation.signs 2 0x86716194) = box17503_8_gram489_run0 :=
  box17503_8_gram489_run0_eq

private def box17503_8_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram489_run0 0 0 1 8 (26763343663112) false).map Grid.toRows)
private def box17503_8_gram489_left : Option (Grid 11) := box17503_8_gram489_leftRows.map Grid.ofRows
private theorem box17503_8_gram489_left_eq : splitChild? row17503Orientation.signs box17503_8_gram489_run0 0 0 1 8 (26763343663112) false = box17503_8_gram489_left := by decide +kernel

private def box17503_8_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram489_run0 0 0 1 8 (26763343663112) true).map Grid.toRows)
private def box17503_8_gram489_right : Option (Grid 11) := box17503_8_gram489_rightRows.map Grid.ofRows
private theorem box17503_8_gram489_right_eq : splitChild? row17503Orientation.signs box17503_8_gram489_run0 0 0 1 8 (26763343663112) true = box17503_8_gram489_right := by decide +kernel

private def box17503_8_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram489_left.bind (run row17503Orientation.signs 8 0x608286426042428140818431824043104210429660846481408186719271804187318431))).map Grid.toRows)
private def box17503_8_gram490_run0 : Option (Grid 11) := box17503_8_gram490_run0Rows.map Grid.ofRows
private theorem box17503_8_gram490_run0_eq : (box17503_8_gram489_left.bind (run row17503Orientation.signs 8 0x608286426042428140818431824043104210429660846481408186719271804187318431)) = box17503_8_gram490_run0 := by decide +kernel

private def box17503_8_gram490_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram490_run0.bind (run row17503Orientation.signs 8 0x6082864260424281408184318240431042104296))).map Grid.toRows)
private def box17503_8_gram490_run8 : Option (Grid 11) := box17503_8_gram490_run8Rows.map Grid.ofRows
private theorem box17503_8_gram490_run8_eq : (box17503_8_gram490_run0.bind (run row17503Orientation.signs 8 0x6082864260424281408184318240431042104296)) = box17503_8_gram490_run8 := by decide +kernel

private def box17503_8_gram490_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram490_run8.bind (run row17503Orientation.signs 2 0x60828642))).map Grid.toRows)
private def box17503_8_gram490_run16 : Option (Grid 11) := box17503_8_gram490_run16Rows.map Grid.ofRows
private theorem box17503_8_gram490_run16_eq : (box17503_8_gram490_run8.bind (run row17503Orientation.signs 2 0x60828642)) = box17503_8_gram490_run16 := by decide +kernel

private theorem box17503_8_gram490_run : box17503_8_gram489_left.bind (run row17503Orientation.signs 18 0x608286426042428140818431824043104210429660846481408186719271804187318431) = box17503_8_gram490_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x608286426042428140818431824043104210429660846481408186719271804187318431 box17503_8_gram490_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x6082864260424281408184318240431042104296 box17503_8_gram490_run8_eq (box17503_8_gram490_run16_eq))

def box17503_8_gram490 : Tree 11 := .close 18 0x608286426042428140818431824043104210429660846481408186719271804187318431
private theorem box17503_8_gram490_checked : box17503_8_gram490.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram489_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram490_run (by decide +kernel)

private def box17503_8_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram489_right.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5a2856194825464804280918064209062928142814081867184312180612043104210608484a1408180312180))).map Grid.toRows)
private def box17503_8_gram491_run0 : Option (Grid 11) := box17503_8_gram491_run0Rows.map Grid.ofRows
private theorem box17503_8_gram491_run0_eq : (box17503_8_gram489_right.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5a2856194825464804280918064209062928142814081867184312180612043104210608484a1408180312180)) = box17503_8_gram491_run0 := by decide +kernel

private def box17503_8_gram491_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram491_run0.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5a2856194825464804280918064209062928142814081867184312180))).map Grid.toRows)
private def box17503_8_gram491_run8 : Option (Grid 11) := box17503_8_gram491_run8Rows.map Grid.ofRows
private theorem box17503_8_gram491_run8_eq : (box17503_8_gram491_run0.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5a2856194825464804280918064209062928142814081867184312180)) = box17503_8_gram491_run8 := by decide +kernel

private def box17503_8_gram491_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram491_run8.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5a28561948254648042809180))).map Grid.toRows)
private def box17503_8_gram491_run16 : Option (Grid 11) := box17503_8_gram491_run16Rows.map Grid.ofRows
private theorem box17503_8_gram491_run16_eq : (box17503_8_gram491_run8.bind (run row17503Orientation.signs 8 0x86212180824084206120429682a5a28561948254648042809180)) = box17503_8_gram491_run16 := by decide +kernel

private def box17503_8_gram491_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram491_run16.bind (run row17503Orientation.signs 5 0x86212180824084206120))).map Grid.toRows)
private def box17503_8_gram491_run24 : Option (Grid 11) := box17503_8_gram491_run24Rows.map Grid.ofRows
private theorem box17503_8_gram491_run24_eq : (box17503_8_gram491_run16.bind (run row17503Orientation.signs 5 0x86212180824084206120)) = box17503_8_gram491_run24 := by decide +kernel

private theorem box17503_8_gram491_run : box17503_8_gram489_right.bind (run row17503Orientation.signs 29 0x86212180824084206120429682a5a2856194825464804280918064209062928142814081867184312180612043104210608484a1408180312180) = box17503_8_gram491_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x86212180824084206120429682a5a2856194825464804280918064209062928142814081867184312180612043104210608484a1408180312180 box17503_8_gram491_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x86212180824084206120429682a5a2856194825464804280918064209062928142814081867184312180 box17503_8_gram491_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x86212180824084206120429682a5a28561948254648042809180 box17503_8_gram491_run16_eq (box17503_8_gram491_run24_eq)))

def box17503_8_gram491 : Tree 11 := .close 29 0x86212180824084206120429682a5a2856194825464804280918064209062928142814081867184312180612043104210608484a1408180312180
private theorem box17503_8_gram491_checked : box17503_8_gram491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram489_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram491_run (by decide +kernel)

def box17503_8_gram489 : Tree 11 := .split 2 0x86716194 1 8 (26763343663112) box17503_8_gram490 box17503_8_gram491
private theorem box17503_8_gram489_checked : box17503_8_gram489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram487_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram489_run box17503_8_gram489_left_eq box17503_8_gram489_right_eq box17503_8_gram490_checked box17503_8_gram491_checked

def box17503_8_gram487 : Tree 11 := .split 10 0x86719781908191a48431431092a1a07140314310 8 10 (-172840822932960) box17503_8_gram488 box17503_8_gram489
private theorem box17503_8_gram487_checked : box17503_8_gram487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram486_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram487_run box17503_8_gram487_left_eq box17503_8_gram487_right_eq box17503_8_gram488_checked box17503_8_gram489_checked

private def box17503_8_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram486_right.bind (run row17503Orientation.signs 8 0x908191a4a980908191a4a980908153a8a38591a4a98053a8a385908191a4a071a341a04140314310))).map Grid.toRows)
private def box17503_8_gram492_run0 : Option (Grid 11) := box17503_8_gram492_run0Rows.map Grid.ofRows
private theorem box17503_8_gram492_run0_eq : (box17503_8_gram486_right.bind (run row17503Orientation.signs 8 0x908191a4a980908191a4a980908153a8a38591a4a98053a8a385908191a4a071a341a04140314310)) = box17503_8_gram492_run0 := by decide +kernel

private def box17503_8_gram492_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram492_run0.bind (run row17503Orientation.signs 8 0x908191a4a980908191a4a980908153a8a38591a4a98053a8))).map Grid.toRows)
private def box17503_8_gram492_run8 : Option (Grid 11) := box17503_8_gram492_run8Rows.map Grid.ofRows
private theorem box17503_8_gram492_run8_eq : (box17503_8_gram492_run0.bind (run row17503Orientation.signs 8 0x908191a4a980908191a4a980908153a8a38591a4a98053a8)) = box17503_8_gram492_run8 := by decide +kernel

private def box17503_8_gram492_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram492_run8.bind (run row17503Orientation.signs 4 0x908191a4a9809081))).map Grid.toRows)
private def box17503_8_gram492_run16 : Option (Grid 11) := box17503_8_gram492_run16Rows.map Grid.ofRows
private theorem box17503_8_gram492_run16_eq : (box17503_8_gram492_run8.bind (run row17503Orientation.signs 4 0x908191a4a9809081)) = box17503_8_gram492_run16 := by decide +kernel

private theorem box17503_8_gram492_run : box17503_8_gram486_right.bind (run row17503Orientation.signs 20 0x908191a4a980908191a4a980908153a8a38591a4a98053a8a385908191a4a071a341a04140314310) = box17503_8_gram492_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x908191a4a980908191a4a980908153a8a38591a4a98053a8a385908191a4a071a341a04140314310 box17503_8_gram492_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x908191a4a980908191a4a980908153a8a38591a4a98053a8 box17503_8_gram492_run8_eq (box17503_8_gram492_run16_eq))

private def box17503_8_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram492_run16 0 0 8 10 (-172840822932960) false).map Grid.toRows)
private def box17503_8_gram492_left : Option (Grid 11) := box17503_8_gram492_leftRows.map Grid.ofRows
private theorem box17503_8_gram492_left_eq : splitChild? row17503Orientation.signs box17503_8_gram492_run16 0 0 8 10 (-172840822932960) false = box17503_8_gram492_left := by decide +kernel

private def box17503_8_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram492_run16 0 0 8 10 (-172840822932960) true).map Grid.toRows)
private def box17503_8_gram492_right : Option (Grid 11) := box17503_8_gram492_rightRows.map Grid.ofRows
private theorem box17503_8_gram492_right_eq : splitChild? row17503Orientation.signs box17503_8_gram492_run16 0 0 8 10 (-172840822932960) true = box17503_8_gram492_right := by decide +kernel

private def box17503_8_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram492_left.bind (run row17503Orientation.signs 8 0x8462867184a0428082406420429682a56194608487a38073a2534281408186719271a341a03184a04310421064a953a891a8a38591a470a46194a08487a39781408184a0a980))).map Grid.toRows)
private def box17503_8_gram493_run0 : Option (Grid 11) := box17503_8_gram493_run0Rows.map Grid.ofRows
private theorem box17503_8_gram493_run0_eq : (box17503_8_gram492_left.bind (run row17503Orientation.signs 8 0x8462867184a0428082406420429682a56194608487a38073a2534281408186719271a341a03184a04310421064a953a891a8a38591a470a46194a08487a39781408184a0a980)) = box17503_8_gram493_run0 := by decide +kernel

private def box17503_8_gram493_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram493_run0.bind (run row17503Orientation.signs 8 0x8462867184a0428082406420429682a56194608487a38073a2534281408186719271a341a03184a04310421064a953a891a8a38591a4))).map Grid.toRows)
private def box17503_8_gram493_run8 : Option (Grid 11) := box17503_8_gram493_run8Rows.map Grid.ofRows
private theorem box17503_8_gram493_run8_eq : (box17503_8_gram493_run0.bind (run row17503Orientation.signs 8 0x8462867184a0428082406420429682a56194608487a38073a2534281408186719271a341a03184a04310421064a953a891a8a38591a4)) = box17503_8_gram493_run8 := by decide +kernel

private def box17503_8_gram493_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram493_run8.bind (run row17503Orientation.signs 8 0x8462867184a0428082406420429682a56194608487a38073a2534281408186719271a341a031))).map Grid.toRows)
private def box17503_8_gram493_run16 : Option (Grid 11) := box17503_8_gram493_run16Rows.map Grid.ofRows
private theorem box17503_8_gram493_run16_eq : (box17503_8_gram493_run8.bind (run row17503Orientation.signs 8 0x8462867184a0428082406420429682a56194608487a38073a2534281408186719271a341a031)) = box17503_8_gram493_run16 := by decide +kernel

private def box17503_8_gram493_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram493_run16.bind (run row17503Orientation.signs 8 0x8462867184a0428082406420429682a56194608487a3))).map Grid.toRows)
private def box17503_8_gram493_run24 : Option (Grid 11) := box17503_8_gram493_run24Rows.map Grid.ofRows
private theorem box17503_8_gram493_run24_eq : (box17503_8_gram493_run16.bind (run row17503Orientation.signs 8 0x8462867184a0428082406420429682a56194608487a3)) = box17503_8_gram493_run24 := by decide +kernel

private def box17503_8_gram493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram493_run24.bind (run row17503Orientation.signs 3 0x8462867184a0))).map Grid.toRows)
private def box17503_8_gram493_run32 : Option (Grid 11) := box17503_8_gram493_run32Rows.map Grid.ofRows
private theorem box17503_8_gram493_run32_eq : (box17503_8_gram493_run24.bind (run row17503Orientation.signs 3 0x8462867184a0)) = box17503_8_gram493_run32 := by decide +kernel

private theorem box17503_8_gram493_run : box17503_8_gram492_left.bind (run row17503Orientation.signs 35 0x8462867184a0428082406420429682a56194608487a38073a2534281408186719271a341a03184a04310421064a953a891a8a38591a470a46194a08487a39781408184a0a980) = box17503_8_gram493_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x8462867184a0428082406420429682a56194608487a38073a2534281408186719271a341a03184a04310421064a953a891a8a38591a470a46194a08487a39781408184a0a980 box17503_8_gram493_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x8462867184a0428082406420429682a56194608487a38073a2534281408186719271a341a03184a04310421064a953a891a8a38591a4 box17503_8_gram493_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x8462867184a0428082406420429682a56194608487a38073a2534281408186719271a341a031 box17503_8_gram493_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x8462867184a0428082406420429682a56194608487a3 box17503_8_gram493_run24_eq (box17503_8_gram493_run32_eq))))

def box17503_8_gram493 : Tree 11 := .close 35 0x8462867184a0428082406420429682a56194608487a38073a2534281408186719271a341a03184a04310421064a953a891a8a38591a470a46194a08487a39781408184a0a980
private theorem box17503_8_gram493_checked : box17503_8_gram493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram492_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram493_run (by decide +kernel)

private def box17503_8_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram492_right.bind (run row17503Orientation.signs 6 0x867142a06194a25384a953a8))).map Grid.toRows)
private def box17503_8_gram494_run0 : Option (Grid 11) := box17503_8_gram494_run0Rows.map Grid.ofRows
private theorem box17503_8_gram494_run0_eq : (box17503_8_gram492_right.bind (run row17503Orientation.signs 6 0x867142a06194a25384a953a8)) = box17503_8_gram494_run0 := by decide +kernel

private theorem box17503_8_gram494_run : box17503_8_gram492_right.bind (run row17503Orientation.signs 6 0x867142a06194a25384a953a8) = box17503_8_gram494_run0 :=
  box17503_8_gram494_run0_eq

private def box17503_8_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram494_run0 0 0 1 8 (26763343663112) false).map Grid.toRows)
private def box17503_8_gram494_left : Option (Grid 11) := box17503_8_gram494_leftRows.map Grid.ofRows
private theorem box17503_8_gram494_left_eq : splitChild? row17503Orientation.signs box17503_8_gram494_run0 0 0 1 8 (26763343663112) false = box17503_8_gram494_left := by decide +kernel

private def box17503_8_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram494_run0 0 0 1 8 (26763343663112) true).map Grid.toRows)
private def box17503_8_gram494_right : Option (Grid 11) := box17503_8_gram494_rightRows.map Grid.ofRows
private theorem box17503_8_gram494_right_eq : splitChild? row17503Orientation.signs box17503_8_gram494_run0 0 0 1 8 (26763343663112) true = box17503_8_gram494_right := by decide +kernel

private def box17503_8_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram494_left.bind (run row17503Orientation.signs 8 0x864242818421218082406420429682a5608464819281428140818671804187318431))).map Grid.toRows)
private def box17503_8_gram495_run0 : Option (Grid 11) := box17503_8_gram495_run0Rows.map Grid.ofRows
private theorem box17503_8_gram495_run0_eq : (box17503_8_gram494_left.bind (run row17503Orientation.signs 8 0x864242818421218082406420429682a5608464819281428140818671804187318431)) = box17503_8_gram495_run0 := by decide +kernel

private def box17503_8_gram495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram495_run0.bind (run row17503Orientation.signs 8 0x864242818421218082406420429682a56084))).map Grid.toRows)
private def box17503_8_gram495_run8 : Option (Grid 11) := box17503_8_gram495_run8Rows.map Grid.ofRows
private theorem box17503_8_gram495_run8_eq : (box17503_8_gram495_run0.bind (run row17503Orientation.signs 8 0x864242818421218082406420429682a56084)) = box17503_8_gram495_run8 := by decide +kernel

private def box17503_8_gram495_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram495_run8.bind (run row17503Orientation.signs 1 0x8642))).map Grid.toRows)
private def box17503_8_gram495_run16 : Option (Grid 11) := box17503_8_gram495_run16Rows.map Grid.ofRows
private theorem box17503_8_gram495_run16_eq : (box17503_8_gram495_run8.bind (run row17503Orientation.signs 1 0x8642)) = box17503_8_gram495_run16 := by decide +kernel

private theorem box17503_8_gram495_run : box17503_8_gram494_left.bind (run row17503Orientation.signs 17 0x864242818421218082406420429682a5608464819281428140818671804187318431) = box17503_8_gram495_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x864242818421218082406420429682a5608464819281428140818671804187318431 box17503_8_gram495_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x864242818421218082406420429682a56084 box17503_8_gram495_run8_eq (box17503_8_gram495_run16_eq))

def box17503_8_gram495 : Tree 11 := .close 17 0x864242818421218082406420429682a5608464819281428140818671804187318431
private theorem box17503_8_gram495_checked : box17503_8_gram495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram494_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram495_run (by decide +kernel)

private def box17503_8_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram494_right.bind (run row17503Orientation.signs 8 0x8420429682a5408184906480a253906242814081867192718431a321218061204310608484a19781408180312180))).map Grid.toRows)
private def box17503_8_gram496_run0 : Option (Grid 11) := box17503_8_gram496_run0Rows.map Grid.ofRows
private theorem box17503_8_gram496_run0_eq : (box17503_8_gram494_right.bind (run row17503Orientation.signs 8 0x8420429682a5408184906480a253906242814081867192718431a321218061204310608484a19781408180312180)) = box17503_8_gram496_run0 := by decide +kernel

private def box17503_8_gram496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram496_run0.bind (run row17503Orientation.signs 8 0x8420429682a5408184906480a253906242814081867192718431a3212180))).map Grid.toRows)
private def box17503_8_gram496_run8 : Option (Grid 11) := box17503_8_gram496_run8Rows.map Grid.ofRows
private theorem box17503_8_gram496_run8_eq : (box17503_8_gram496_run0.bind (run row17503Orientation.signs 8 0x8420429682a5408184906480a253906242814081867192718431a3212180)) = box17503_8_gram496_run8 := by decide +kernel

private def box17503_8_gram496_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram496_run8.bind (run row17503Orientation.signs 7 0x8420429682a5408184906480a253))).map Grid.toRows)
private def box17503_8_gram496_run16 : Option (Grid 11) := box17503_8_gram496_run16Rows.map Grid.ofRows
private theorem box17503_8_gram496_run16_eq : (box17503_8_gram496_run8.bind (run row17503Orientation.signs 7 0x8420429682a5408184906480a253)) = box17503_8_gram496_run16 := by decide +kernel

private theorem box17503_8_gram496_run : box17503_8_gram494_right.bind (run row17503Orientation.signs 23 0x8420429682a5408184906480a253906242814081867192718431a321218061204310608484a19781408180312180) = box17503_8_gram496_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8420429682a5408184906480a253906242814081867192718431a321218061204310608484a19781408180312180 box17503_8_gram496_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8420429682a5408184906480a253906242814081867192718431a3212180 box17503_8_gram496_run8_eq (box17503_8_gram496_run16_eq))

def box17503_8_gram496 : Tree 11 := .close 23 0x8420429682a5408184906480a253906242814081867192718431a321218061204310608484a19781408180312180
private theorem box17503_8_gram496_checked : box17503_8_gram496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram494_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram496_run (by decide +kernel)

def box17503_8_gram494 : Tree 11 := .split 6 0x867142a06194a25384a953a8 1 8 (26763343663112) box17503_8_gram495 box17503_8_gram496
private theorem box17503_8_gram494_checked : box17503_8_gram494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram492_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram494_run box17503_8_gram494_left_eq box17503_8_gram494_right_eq box17503_8_gram495_checked box17503_8_gram496_checked

def box17503_8_gram492 : Tree 11 := .split 20 0x908191a4a980908191a4a980908153a8a38591a4a98053a8a385908191a4a071a341a04140314310 8 10 (-172840822932960) box17503_8_gram493 box17503_8_gram494
private theorem box17503_8_gram492_checked : box17503_8_gram492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram486_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram492_run box17503_8_gram492_left_eq box17503_8_gram492_right_eq box17503_8_gram493_checked box17503_8_gram494_checked

def box17503_8_gram486 : Tree 11 := .split 15 0x4031a9804310403161204310321043817281908170814081904187312180 1 10 (172840822932959) box17503_8_gram487 box17503_8_gram492
private theorem box17503_8_gram486_checked : box17503_8_gram486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram485_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram486_run box17503_8_gram486_left_eq box17503_8_gram486_right_eq box17503_8_gram487_checked box17503_8_gram492_checked

private def box17503_8_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram485_right.bind (run row17503Orientation.signs 8 0x4210408184a9a98090819041218091a840818031))).map Grid.toRows)
private def box17503_8_gram497_run0 : Option (Grid 11) := box17503_8_gram497_run0Rows.map Grid.ofRows
private theorem box17503_8_gram497_run0_eq : (box17503_8_gram485_right.bind (run row17503Orientation.signs 8 0x4210408184a9a98090819041218091a840818031)) = box17503_8_gram497_run0 := by decide +kernel

private def box17503_8_gram497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram497_run0.bind (run row17503Orientation.signs 2 0x42104081))).map Grid.toRows)
private def box17503_8_gram497_run8 : Option (Grid 11) := box17503_8_gram497_run8Rows.map Grid.ofRows
private theorem box17503_8_gram497_run8_eq : (box17503_8_gram497_run0.bind (run row17503Orientation.signs 2 0x42104081)) = box17503_8_gram497_run8 := by decide +kernel

private theorem box17503_8_gram497_run : box17503_8_gram485_right.bind (run row17503Orientation.signs 10 0x4210408184a9a98090819041218091a840818031) = box17503_8_gram497_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x4210408184a9a98090819041218091a840818031 box17503_8_gram497_run0_eq (box17503_8_gram497_run8_eq)

private def box17503_8_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram497_run8 0 0 1 10 (172840822932959) false).map Grid.toRows)
private def box17503_8_gram497_left : Option (Grid 11) := box17503_8_gram497_leftRows.map Grid.ofRows
private theorem box17503_8_gram497_left_eq : splitChild? row17503Orientation.signs box17503_8_gram497_run8 0 0 1 10 (172840822932959) false = box17503_8_gram497_left := by decide +kernel

private def box17503_8_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram497_run8 0 0 1 10 (172840822932959) true).map Grid.toRows)
private def box17503_8_gram497_right : Option (Grid 11) := box17503_8_gram497_rightRows.map Grid.ofRows
private theorem box17503_8_gram497_right_eq : splitChild? row17503Orientation.signs box17503_8_gram497_run8 0 0 1 10 (172840822932959) true = box17503_8_gram497_right := by decide +kernel

private def box17503_8_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram497_left.bind (run row17503Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box17503_8_gram498_run0 : Option (Grid 11) := box17503_8_gram498_run0Rows.map Grid.ofRows
private theorem box17503_8_gram498_run0_eq : (box17503_8_gram497_left.bind (run row17503Orientation.signs 1 0x42a1)) = box17503_8_gram498_run0 := by decide +kernel

private theorem box17503_8_gram498_run : box17503_8_gram497_left.bind (run row17503Orientation.signs 1 0x42a1) = box17503_8_gram498_run0 :=
  box17503_8_gram498_run0_eq

private def box17503_8_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram498_run0 0 0 8 10 (-172840822932960) false).map Grid.toRows)
private def box17503_8_gram498_left : Option (Grid 11) := box17503_8_gram498_leftRows.map Grid.ofRows
private theorem box17503_8_gram498_left_eq : splitChild? row17503Orientation.signs box17503_8_gram498_run0 0 0 8 10 (-172840822932960) false = box17503_8_gram498_left := by decide +kernel

private def box17503_8_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram498_run0 0 0 8 10 (-172840822932960) true).map Grid.toRows)
private def box17503_8_gram498_right : Option (Grid 11) := box17503_8_gram498_rightRows.map Grid.ofRows
private theorem box17503_8_gram498_right_eq : splitChild? row17503Orientation.signs box17503_8_gram498_run0 0 0 8 10 (-172840822932960) true = box17503_8_gram498_right := by decide +kernel

private def box17503_8_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram498_left.bind (run row17503Orientation.signs 8 0x8420429682a5a28564828671824042966194428084a964a987a192a1a980))).map Grid.toRows)
private def box17503_8_gram499_run0 : Option (Grid 11) := box17503_8_gram499_run0Rows.map Grid.ofRows
private theorem box17503_8_gram499_run0_eq : (box17503_8_gram498_left.bind (run row17503Orientation.signs 8 0x8420429682a5a28564828671824042966194428084a964a987a192a1a980)) = box17503_8_gram499_run0 := by decide +kernel

private def box17503_8_gram499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram499_run0.bind (run row17503Orientation.signs 7 0x8420429682a5a285648286718240))).map Grid.toRows)
private def box17503_8_gram499_run8 : Option (Grid 11) := box17503_8_gram499_run8Rows.map Grid.ofRows
private theorem box17503_8_gram499_run8_eq : (box17503_8_gram499_run0.bind (run row17503Orientation.signs 7 0x8420429682a5a285648286718240)) = box17503_8_gram499_run8 := by decide +kernel

private theorem box17503_8_gram499_run : box17503_8_gram498_left.bind (run row17503Orientation.signs 15 0x8420429682a5a28564828671824042966194428084a964a987a192a1a980) = box17503_8_gram499_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8420429682a5a28564828671824042966194428084a964a987a192a1a980 box17503_8_gram499_run0_eq (box17503_8_gram499_run8_eq)

def box17503_8_gram499 : Tree 11 := .close 15 0x8420429682a5a28564828671824042966194428084a964a987a192a1a980
private theorem box17503_8_gram499_checked : box17503_8_gram499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram498_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram499_run (by decide +kernel)

private def box17503_8_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram498_right.bind (run row17503Orientation.signs 6 0x321082a5a385a28591a491a8))).map Grid.toRows)
private def box17503_8_gram500_run0 : Option (Grid 11) := box17503_8_gram500_run0Rows.map Grid.ofRows
private theorem box17503_8_gram500_run0_eq : (box17503_8_gram498_right.bind (run row17503Orientation.signs 6 0x321082a5a385a28591a491a8)) = box17503_8_gram500_run0 := by decide +kernel

private theorem box17503_8_gram500_run : box17503_8_gram498_right.bind (run row17503Orientation.signs 6 0x321082a5a385a28591a491a8) = box17503_8_gram500_run0 :=
  box17503_8_gram500_run0_eq

private def box17503_8_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram500_run0 0 0 1 8 (75712822480597) false).map Grid.toRows)
private def box17503_8_gram500_left : Option (Grid 11) := box17503_8_gram500_leftRows.map Grid.ofRows
private theorem box17503_8_gram500_left_eq : splitChild? row17503Orientation.signs box17503_8_gram500_run0 0 0 1 8 (75712822480597) false = box17503_8_gram500_left := by decide +kernel

private def box17503_8_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram500_run0 0 0 1 8 (75712822480597) true).map Grid.toRows)
private def box17503_8_gram500_right : Option (Grid 11) := box17503_8_gram500_rightRows.map Grid.ofRows
private theorem box17503_8_gram500_right_eq : splitChild? row17503Orientation.signs box17503_8_gram500_run0 0 0 1 8 (75712822480597) true = box17503_8_gram500_right := by decide +kernel

private def box17503_8_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram500_left.bind (run row17503Orientation.signs 8 0x86212180821021a982a5a28591a461948692917297629281728182717261218064206120729682a5a2856194825491a2a98042802180642082a5a285825492814081a0414280218084a1908140818031))).map Grid.toRows)
private def box17503_8_gram501_run0 : Option (Grid 11) := box17503_8_gram501_run0Rows.map Grid.ofRows
private theorem box17503_8_gram501_run0_eq : (box17503_8_gram500_left.bind (run row17503Orientation.signs 8 0x86212180821021a982a5a28591a461948692917297629281728182717261218064206120729682a5a2856194825491a2a98042802180642082a5a285825492814081a0414280218084a1908140818031)) = box17503_8_gram501_run0 := by decide +kernel

private def box17503_8_gram501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram501_run0.bind (run row17503Orientation.signs 8 0x86212180821021a982a5a28591a461948692917297629281728182717261218064206120729682a5a2856194825491a2a98042802180642082a5a28582549281))).map Grid.toRows)
private def box17503_8_gram501_run8 : Option (Grid 11) := box17503_8_gram501_run8Rows.map Grid.ofRows
private theorem box17503_8_gram501_run8_eq : (box17503_8_gram501_run0.bind (run row17503Orientation.signs 8 0x86212180821021a982a5a28591a461948692917297629281728182717261218064206120729682a5a2856194825491a2a98042802180642082a5a28582549281)) = box17503_8_gram501_run8 := by decide +kernel

private def box17503_8_gram501_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram501_run8.bind (run row17503Orientation.signs 8 0x86212180821021a982a5a28591a461948692917297629281728182717261218064206120729682a5a2856194825491a2))).map Grid.toRows)
private def box17503_8_gram501_run16 : Option (Grid 11) := box17503_8_gram501_run16Rows.map Grid.ofRows
private theorem box17503_8_gram501_run16_eq : (box17503_8_gram501_run8.bind (run row17503Orientation.signs 8 0x86212180821021a982a5a28591a461948692917297629281728182717261218064206120729682a5a2856194825491a2)) = box17503_8_gram501_run16 := by decide +kernel

private def box17503_8_gram501_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram501_run16.bind (run row17503Orientation.signs 8 0x86212180821021a982a5a28591a4619486929172976292817281827172612180))).map Grid.toRows)
private def box17503_8_gram501_run24 : Option (Grid 11) := box17503_8_gram501_run24Rows.map Grid.ofRows
private theorem box17503_8_gram501_run24_eq : (box17503_8_gram501_run16.bind (run row17503Orientation.signs 8 0x86212180821021a982a5a28591a4619486929172976292817281827172612180)) = box17503_8_gram501_run24 := by decide +kernel

private def box17503_8_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram501_run24.bind (run row17503Orientation.signs 8 0x86212180821021a982a5a28591a46194))).map Grid.toRows)
private def box17503_8_gram501_run32 : Option (Grid 11) := box17503_8_gram501_run32Rows.map Grid.ofRows
private theorem box17503_8_gram501_run32_eq : (box17503_8_gram501_run24.bind (run row17503Orientation.signs 8 0x86212180821021a982a5a28591a46194)) = box17503_8_gram501_run32 := by decide +kernel

private theorem box17503_8_gram501_run : box17503_8_gram500_left.bind (run row17503Orientation.signs 40 0x86212180821021a982a5a28591a461948692917297629281728182717261218064206120729682a5a2856194825491a2a98042802180642082a5a285825492814081a0414280218084a1908140818031) = box17503_8_gram501_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x86212180821021a982a5a28591a461948692917297629281728182717261218064206120729682a5a2856194825491a2a98042802180642082a5a285825492814081a0414280218084a1908140818031 box17503_8_gram501_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x86212180821021a982a5a28591a461948692917297629281728182717261218064206120729682a5a2856194825491a2a98042802180642082a5a28582549281 box17503_8_gram501_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x86212180821021a982a5a28591a461948692917297629281728182717261218064206120729682a5a2856194825491a2 box17503_8_gram501_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x86212180821021a982a5a28591a4619486929172976292817281827172612180 box17503_8_gram501_run24_eq (box17503_8_gram501_run32_eq))))

def box17503_8_gram501 : Tree 11 := .close 40 0x86212180821021a982a5a28591a461948692917297629281728182717261218064206120729682a5a2856194825491a2a98042802180642082a5a285825492814081a0414280218084a1908140818031
private theorem box17503_8_gram501_checked : box17503_8_gram501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram500_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram501_run (by decide +kernel)

private def box17503_8_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram500_right.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a285905292a1938182717261a3212180612050a882a5a285619495a3504354a182312180321064a953a8729682a5a28591a451a49381438192818231a321a980218091a851a890a8a09882a5a28584a1a081908182318031))).map Grid.toRows)
private def box17503_8_gram502_run0 : Option (Grid 11) := box17503_8_gram502_run0Rows.map Grid.ofRows
private theorem box17503_8_gram502_run0_eq : (box17503_8_gram500_right.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a285905292a1938182717261a3212180612050a882a5a285619495a3504354a182312180321064a953a8729682a5a28591a451a49381438192818231a321a980218091a851a890a8a09882a5a28584a1a081908182318031)) = box17503_8_gram502_run0 := by decide +kernel

private def box17503_8_gram502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram502_run0.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a285905292a1938182717261a3212180612050a882a5a285619495a3504354a182312180321064a953a8729682a5a28591a451a49381438192818231a321a980218091a851a890a8))).map Grid.toRows)
private def box17503_8_gram502_run8 : Option (Grid 11) := box17503_8_gram502_run8Rows.map Grid.ofRows
private theorem box17503_8_gram502_run8_eq : (box17503_8_gram502_run0.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a285905292a1938182717261a3212180612050a882a5a285619495a3504354a182312180321064a953a8729682a5a28591a451a49381438192818231a321a980218091a851a890a8)) = box17503_8_gram502_run8 := by decide +kernel

private def box17503_8_gram502_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram502_run8.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a285905292a1938182717261a3212180612050a882a5a285619495a3504354a182312180321064a953a8729682a5a28591a451a493814381))).map Grid.toRows)
private def box17503_8_gram502_run16 : Option (Grid 11) := box17503_8_gram502_run16Rows.map Grid.ofRows
private theorem box17503_8_gram502_run16_eq : (box17503_8_gram502_run8.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a285905292a1938182717261a3212180612050a882a5a285619495a3504354a182312180321064a953a8729682a5a28591a451a493814381)) = box17503_8_gram502_run16 := by decide +kernel

private def box17503_8_gram502_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram502_run16.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a285905292a1938182717261a3212180612050a882a5a285619495a3504354a182312180321064a9))).map Grid.toRows)
private def box17503_8_gram502_run24 : Option (Grid 11) := box17503_8_gram502_run24Rows.map Grid.ofRows
private theorem box17503_8_gram502_run24_eq : (box17503_8_gram502_run16.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a285905292a1938182717261a3212180612050a882a5a285619495a3504354a182312180321064a9)) = box17503_8_gram502_run24 := by decide +kernel

private def box17503_8_gram502_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram502_run24.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a285905292a1938182717261a3212180612050a882a5a285))).map Grid.toRows)
private def box17503_8_gram502_run32 : Option (Grid 11) := box17503_8_gram502_run32Rows.map Grid.ofRows
private theorem box17503_8_gram502_run32_eq : (box17503_8_gram502_run24.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a285905292a1938182717261a3212180612050a882a5a285)) = box17503_8_gram502_run32 := by decide +kernel

private def box17503_8_gram502_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram502_run32.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a285905292a19381))).map Grid.toRows)
private def box17503_8_gram502_run40 : Option (Grid 11) := box17503_8_gram502_run40Rows.map Grid.ofRows
private theorem box17503_8_gram502_run40_eq : (box17503_8_gram502_run32.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a285905292a19381)) = box17503_8_gram502_run40 := by decide +kernel

private def box17503_8_gram502_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram502_run40.bind (run row17503Orientation.signs 4 0x8291928182319180))).map Grid.toRows)
private def box17503_8_gram502_run48 : Option (Grid 11) := box17503_8_gram502_run48Rows.map Grid.ofRows
private theorem box17503_8_gram502_run48_eq : (box17503_8_gram502_run40.bind (run row17503Orientation.signs 4 0x8291928182319180)) = box17503_8_gram502_run48 := by decide +kernel

private theorem box17503_8_gram502_run : box17503_8_gram500_right.bind (run row17503Orientation.signs 52 0x82919281823191802130321032a921a9a285905292a1938182717261a3212180612050a882a5a285619495a3504354a182312180321064a953a8729682a5a28591a451a49381438192818231a321a980218091a851a890a8a09882a5a28584a1a081908182318031) = box17503_8_gram502_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x82919281823191802130321032a921a9a285905292a1938182717261a3212180612050a882a5a285619495a3504354a182312180321064a953a8729682a5a28591a451a49381438192818231a321a980218091a851a890a8a09882a5a28584a1a081908182318031 box17503_8_gram502_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x82919281823191802130321032a921a9a285905292a1938182717261a3212180612050a882a5a285619495a3504354a182312180321064a953a8729682a5a28591a451a49381438192818231a321a980218091a851a890a8 box17503_8_gram502_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x82919281823191802130321032a921a9a285905292a1938182717261a3212180612050a882a5a285619495a3504354a182312180321064a953a8729682a5a28591a451a493814381 box17503_8_gram502_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x82919281823191802130321032a921a9a285905292a1938182717261a3212180612050a882a5a285619495a3504354a182312180321064a9 box17503_8_gram502_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x82919281823191802130321032a921a9a285905292a1938182717261a3212180612050a882a5a285 box17503_8_gram502_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x82919281823191802130321032a921a9a285905292a19381 box17503_8_gram502_run40_eq (box17503_8_gram502_run48_eq))))))

def box17503_8_gram502 : Tree 11 := .close 52 0x82919281823191802130321032a921a9a285905292a1938182717261a3212180612050a882a5a285619495a3504354a182312180321064a953a8729682a5a28591a451a49381438192818231a321a980218091a851a890a8a09882a5a28584a1a081908182318031
private theorem box17503_8_gram502_checked : box17503_8_gram502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram500_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram502_run (by decide +kernel)

def box17503_8_gram500 : Tree 11 := .split 6 0x321082a5a385a28591a491a8 1 8 (75712822480597) box17503_8_gram501 box17503_8_gram502
private theorem box17503_8_gram500_checked : box17503_8_gram500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram498_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram500_run box17503_8_gram500_left_eq box17503_8_gram500_right_eq box17503_8_gram501_checked box17503_8_gram502_checked

def box17503_8_gram498 : Tree 11 := .split 1 0x42a1 8 10 (-172840822932960) box17503_8_gram499 box17503_8_gram500
private theorem box17503_8_gram498_checked : box17503_8_gram498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram497_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram498_run box17503_8_gram498_left_eq box17503_8_gram498_right_eq box17503_8_gram499_checked box17503_8_gram500_checked

private def box17503_8_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram497_right.bind (run row17503Orientation.signs 3 0x91a887a1a041))).map Grid.toRows)
private def box17503_8_gram503_run0 : Option (Grid 11) := box17503_8_gram503_run0Rows.map Grid.ofRows
private theorem box17503_8_gram503_run0_eq : (box17503_8_gram497_right.bind (run row17503Orientation.signs 3 0x91a887a1a041)) = box17503_8_gram503_run0 := by decide +kernel

private theorem box17503_8_gram503_run : box17503_8_gram497_right.bind (run row17503Orientation.signs 3 0x91a887a1a041) = box17503_8_gram503_run0 :=
  box17503_8_gram503_run0_eq

private def box17503_8_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram503_run0 0 0 8 10 (-172840822932960) false).map Grid.toRows)
private def box17503_8_gram503_left : Option (Grid 11) := box17503_8_gram503_leftRows.map Grid.ofRows
private theorem box17503_8_gram503_left_eq : splitChild? row17503Orientation.signs box17503_8_gram503_run0 0 0 8 10 (-172840822932960) false = box17503_8_gram503_left := by decide +kernel

private def box17503_8_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram503_run0 0 0 8 10 (-172840822932960) true).map Grid.toRows)
private def box17503_8_gram503_right : Option (Grid 11) := box17503_8_gram503_rightRows.map Grid.ofRows
private theorem box17503_8_gram503_right_eq : splitChild? row17503Orientation.signs box17503_8_gram503_run0 0 0 8 10 (-172840822932960) true = box17503_8_gram503_right := by decide +kernel

private def box17503_8_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram503_left.bind (run row17503Orientation.signs 2 0x91a891a4))).map Grid.toRows)
private def box17503_8_gram504_run0 : Option (Grid 11) := box17503_8_gram504_run0Rows.map Grid.ofRows
private theorem box17503_8_gram504_run0_eq : (box17503_8_gram503_left.bind (run row17503Orientation.signs 2 0x91a891a4)) = box17503_8_gram504_run0 := by decide +kernel

private theorem box17503_8_gram504_run : box17503_8_gram503_left.bind (run row17503Orientation.signs 2 0x91a891a4) = box17503_8_gram504_run0 :=
  box17503_8_gram504_run0_eq

def box17503_8_gram504 : Tree 11 := .close 2 0x91a891a4
private theorem box17503_8_gram504_checked : box17503_8_gram504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram503_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram504_run (by decide +kernel)

private def box17503_8_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram503_right.bind (run row17503Orientation.signs 8 0x64a953a87296a38591a461949271a980218064a9729682a591a4a2539781728190819271a031a321a980218053a8729682a5a38591a4a25397819271a031a9802180321053a882a5a38591a497819081a031a321a98053a891a4))).map Grid.toRows)
private def box17503_8_gram505_run0 : Option (Grid 11) := box17503_8_gram505_run0Rows.map Grid.ofRows
private theorem box17503_8_gram505_run0_eq : (box17503_8_gram503_right.bind (run row17503Orientation.signs 8 0x64a953a87296a38591a461949271a980218064a9729682a591a4a2539781728190819271a031a321a980218053a8729682a5a38591a4a25397819271a031a9802180321053a882a5a38591a497819081a031a321a98053a891a4)) = box17503_8_gram505_run0 := by decide +kernel

private def box17503_8_gram505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram505_run0.bind (run row17503Orientation.signs 8 0x64a953a87296a38591a461949271a980218064a9729682a591a4a2539781728190819271a031a321a980218053a8729682a5a38591a4a25397819271a031a9802180321053a882a5a385))).map Grid.toRows)
private def box17503_8_gram505_run8 : Option (Grid 11) := box17503_8_gram505_run8Rows.map Grid.ofRows
private theorem box17503_8_gram505_run8_eq : (box17503_8_gram505_run0.bind (run row17503Orientation.signs 8 0x64a953a87296a38591a461949271a980218064a9729682a591a4a2539781728190819271a031a321a980218053a8729682a5a38591a4a25397819271a031a9802180321053a882a5a385)) = box17503_8_gram505_run8 := by decide +kernel

private def box17503_8_gram505_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram505_run8.bind (run row17503Orientation.signs 8 0x64a953a87296a38591a461949271a980218064a9729682a591a4a2539781728190819271a031a321a980218053a8729682a5a38591a4a2539781))).map Grid.toRows)
private def box17503_8_gram505_run16 : Option (Grid 11) := box17503_8_gram505_run16Rows.map Grid.ofRows
private theorem box17503_8_gram505_run16_eq : (box17503_8_gram505_run8.bind (run row17503Orientation.signs 8 0x64a953a87296a38591a461949271a980218064a9729682a591a4a2539781728190819271a031a321a980218053a8729682a5a38591a4a2539781)) = box17503_8_gram505_run16 := by decide +kernel

private def box17503_8_gram505_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram505_run16.bind (run row17503Orientation.signs 8 0x64a953a87296a38591a461949271a980218064a9729682a591a4a2539781728190819271a031a321a980))).map Grid.toRows)
private def box17503_8_gram505_run24 : Option (Grid 11) := box17503_8_gram505_run24Rows.map Grid.ofRows
private theorem box17503_8_gram505_run24_eq : (box17503_8_gram505_run16.bind (run row17503Orientation.signs 8 0x64a953a87296a38591a461949271a980218064a9729682a591a4a2539781728190819271a031a321a980)) = box17503_8_gram505_run24 := by decide +kernel

private def box17503_8_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram505_run24.bind (run row17503Orientation.signs 8 0x64a953a87296a38591a461949271a980218064a9729682a591a4))).map Grid.toRows)
private def box17503_8_gram505_run32 : Option (Grid 11) := box17503_8_gram505_run32Rows.map Grid.ofRows
private theorem box17503_8_gram505_run32_eq : (box17503_8_gram505_run24.bind (run row17503Orientation.signs 8 0x64a953a87296a38591a461949271a980218064a9729682a591a4)) = box17503_8_gram505_run32 := by decide +kernel

private def box17503_8_gram505_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram505_run32.bind (run row17503Orientation.signs 5 0x64a953a87296a38591a4))).map Grid.toRows)
private def box17503_8_gram505_run40 : Option (Grid 11) := box17503_8_gram505_run40Rows.map Grid.ofRows
private theorem box17503_8_gram505_run40_eq : (box17503_8_gram505_run32.bind (run row17503Orientation.signs 5 0x64a953a87296a38591a4)) = box17503_8_gram505_run40 := by decide +kernel

private theorem box17503_8_gram505_run : box17503_8_gram503_right.bind (run row17503Orientation.signs 45 0x64a953a87296a38591a461949271a980218064a9729682a591a4a2539781728190819271a031a321a980218053a8729682a5a38591a4a25397819271a031a9802180321053a882a5a38591a497819081a031a321a98053a891a4) = box17503_8_gram505_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x64a953a87296a38591a461949271a980218064a9729682a591a4a2539781728190819271a031a321a980218053a8729682a5a38591a4a25397819271a031a9802180321053a882a5a38591a497819081a031a321a98053a891a4 box17503_8_gram505_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x64a953a87296a38591a461949271a980218064a9729682a591a4a2539781728190819271a031a321a980218053a8729682a5a38591a4a25397819271a031a9802180321053a882a5a385 box17503_8_gram505_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x64a953a87296a38591a461949271a980218064a9729682a591a4a2539781728190819271a031a321a980218053a8729682a5a38591a4a2539781 box17503_8_gram505_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x64a953a87296a38591a461949271a980218064a9729682a591a4a2539781728190819271a031a321a980 box17503_8_gram505_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x64a953a87296a38591a461949271a980218064a9729682a591a4 box17503_8_gram505_run32_eq (box17503_8_gram505_run40_eq)))))

private def box17503_8_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram505_run40 0 0 1 8 (75712822480597) false).map Grid.toRows)
private def box17503_8_gram505_left : Option (Grid 11) := box17503_8_gram505_leftRows.map Grid.ofRows
private theorem box17503_8_gram505_left_eq : splitChild? row17503Orientation.signs box17503_8_gram505_run40 0 0 1 8 (75712822480597) false = box17503_8_gram505_left := by decide +kernel

private def box17503_8_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram505_run40 0 0 1 8 (75712822480597) true).map Grid.toRows)
private def box17503_8_gram505_right : Option (Grid 11) := box17503_8_gram505_rightRows.map Grid.ofRows
private theorem box17503_8_gram505_right_eq : splitChild? row17503Orientation.signs box17503_8_gram505_run40 0 0 1 8 (75712822480597) true = box17503_8_gram505_right := by decide +kernel

private def box17503_8_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram505_left.bind (run row17503Orientation.signs 8 0x806282918671927182717261918021806120729682a561946084a253906287a184a160814081867192718031a321218061203210))).map Grid.toRows)
private def box17503_8_gram506_run0 : Option (Grid 11) := box17503_8_gram506_run0Rows.map Grid.ofRows
private theorem box17503_8_gram506_run0_eq : (box17503_8_gram505_left.bind (run row17503Orientation.signs 8 0x806282918671927182717261918021806120729682a561946084a253906287a184a160814081867192718031a321218061203210)) = box17503_8_gram506_run0 := by decide +kernel

private def box17503_8_gram506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram506_run0.bind (run row17503Orientation.signs 8 0x806282918671927182717261918021806120729682a561946084a253906287a184a16081))).map Grid.toRows)
private def box17503_8_gram506_run8 : Option (Grid 11) := box17503_8_gram506_run8Rows.map Grid.ofRows
private theorem box17503_8_gram506_run8_eq : (box17503_8_gram506_run0.bind (run row17503Orientation.signs 8 0x806282918671927182717261918021806120729682a561946084a253906287a184a16081)) = box17503_8_gram506_run8 := by decide +kernel

private def box17503_8_gram506_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram506_run8.bind (run row17503Orientation.signs 8 0x8062829186719271827172619180218061207296))).map Grid.toRows)
private def box17503_8_gram506_run16 : Option (Grid 11) := box17503_8_gram506_run16Rows.map Grid.ofRows
private theorem box17503_8_gram506_run16_eq : (box17503_8_gram506_run8.bind (run row17503Orientation.signs 8 0x8062829186719271827172619180218061207296)) = box17503_8_gram506_run16 := by decide +kernel

private def box17503_8_gram506_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram506_run16.bind (run row17503Orientation.signs 2 0x80628291))).map Grid.toRows)
private def box17503_8_gram506_run24 : Option (Grid 11) := box17503_8_gram506_run24Rows.map Grid.ofRows
private theorem box17503_8_gram506_run24_eq : (box17503_8_gram506_run16.bind (run row17503Orientation.signs 2 0x80628291)) = box17503_8_gram506_run24 := by decide +kernel

private theorem box17503_8_gram506_run : box17503_8_gram505_left.bind (run row17503Orientation.signs 26 0x806282918671927182717261918021806120729682a561946084a253906287a184a160814081867192718031a321218061203210) = box17503_8_gram506_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x806282918671927182717261918021806120729682a561946084a253906287a184a160814081867192718031a321218061203210 box17503_8_gram506_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x806282918671927182717261918021806120729682a561946084a253906287a184a16081 box17503_8_gram506_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8062829186719271827172619180218061207296 box17503_8_gram506_run16_eq (box17503_8_gram506_run24_eq)))

def box17503_8_gram506 : Tree 11 := .close 26 0x806282918671927182717261918021806120729682a561946084a253906287a184a160814081867192718031a321218061203210
private theorem box17503_8_gram506_checked : box17503_8_gram506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram505_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram506_run (by decide +kernel)

private def box17503_8_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram505_right.bind (run row17503Orientation.signs 8 0x923193212130321032a921a991a891a4a253a98193813210))).map Grid.toRows)
private def box17503_8_gram507_run0 : Option (Grid 11) := box17503_8_gram507_run0Rows.map Grid.ofRows
private theorem box17503_8_gram507_run0_eq : (box17503_8_gram505_right.bind (run row17503Orientation.signs 8 0x923193212130321032a921a991a891a4a253a98193813210)) = box17503_8_gram507_run0 := by decide +kernel

private def box17503_8_gram507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram507_run0.bind (run row17503Orientation.signs 4 0x9231932121303210))).map Grid.toRows)
private def box17503_8_gram507_run8 : Option (Grid 11) := box17503_8_gram507_run8Rows.map Grid.ofRows
private theorem box17503_8_gram507_run8_eq : (box17503_8_gram507_run0.bind (run row17503Orientation.signs 4 0x9231932121303210)) = box17503_8_gram507_run8 := by decide +kernel

private theorem box17503_8_gram507_run : box17503_8_gram505_right.bind (run row17503Orientation.signs 12 0x923193212130321032a921a991a891a4a253a98193813210) = box17503_8_gram507_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x923193212130321032a921a991a891a4a253a98193813210 box17503_8_gram507_run0_eq (box17503_8_gram507_run8_eq)

def box17503_8_gram507 : Tree 11 := .close 12 0x923193212130321032a921a991a891a4a253a98193813210
private theorem box17503_8_gram507_checked : box17503_8_gram507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram505_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram507_run (by decide +kernel)

def box17503_8_gram505 : Tree 11 := .split 45 0x64a953a87296a38591a461949271a980218064a9729682a591a4a2539781728190819271a031a321a980218053a8729682a5a38591a4a25397819271a031a9802180321053a882a5a38591a497819081a031a321a98053a891a4 1 8 (75712822480597) box17503_8_gram506 box17503_8_gram507
private theorem box17503_8_gram505_checked : box17503_8_gram505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram503_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram505_run box17503_8_gram505_left_eq box17503_8_gram505_right_eq box17503_8_gram506_checked box17503_8_gram507_checked

def box17503_8_gram503 : Tree 11 := .split 3 0x91a887a1a041 8 10 (-172840822932960) box17503_8_gram504 box17503_8_gram505
private theorem box17503_8_gram503_checked : box17503_8_gram503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram497_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram503_run box17503_8_gram503_left_eq box17503_8_gram503_right_eq box17503_8_gram504_checked box17503_8_gram505_checked

def box17503_8_gram497 : Tree 11 := .split 10 0x4210408184a9a98090819041218091a840818031 1 10 (172840822932959) box17503_8_gram498 box17503_8_gram503
private theorem box17503_8_gram497_checked : box17503_8_gram497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram485_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram497_run box17503_8_gram497_left_eq box17503_8_gram497_right_eq box17503_8_gram498_checked box17503_8_gram503_checked

def box17503_8_gram485 : Tree 11 := .split 12 0x91a482a5a285a98082a5a285904182a5a28591a4408184a5 1 8 (51238083071855) box17503_8_gram486 box17503_8_gram497
theorem box17503_8_gram485_checked : box17503_8_gram485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram484_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram485_run box17503_8_gram485_left_eq box17503_8_gram485_right_eq box17503_8_gram486_checked box17503_8_gram497_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
