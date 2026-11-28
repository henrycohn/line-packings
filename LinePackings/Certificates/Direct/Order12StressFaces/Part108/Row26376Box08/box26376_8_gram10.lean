module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box08.Bounds

/-! # Gram checks for row 26376 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram4_right.bind (run row26376Orientation.signs 2 0xba81b041))).map Grid.toRows)
private def box26376_8_gram10_run0 : Option (Grid 12) := box26376_8_gram10_run0Rows.map Grid.ofRows
private theorem box26376_8_gram10_run0_eq : (box26376_8_gram4_right.bind (run row26376Orientation.signs 2 0xba81b041)) = box26376_8_gram10_run0 := by decide +kernel

private theorem box26376_8_gram10_run : box26376_8_gram4_right.bind (run row26376Orientation.signs 2 0xba81b041) = box26376_8_gram10_run0 :=
  box26376_8_gram10_run0_eq

private def box26376_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram10_run0 0 0 3 11 (-63026358839975) false).map Grid.toRows)
private def box26376_8_gram10_left : Option (Grid 12) := box26376_8_gram10_leftRows.map Grid.ofRows
private theorem box26376_8_gram10_left_eq : splitChild? row26376Orientation.signs box26376_8_gram10_run0 0 0 3 11 (-63026358839975) false = box26376_8_gram10_left := by decide +kernel

private def box26376_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram10_run0 0 0 3 11 (-63026358839975) true).map Grid.toRows)
private def box26376_8_gram10_right : Option (Grid 12) := box26376_8_gram10_rightRows.map Grid.ofRows
private theorem box26376_8_gram10_right_eq : splitChild? row26376Orientation.signs box26376_8_gram10_run0 0 0 3 11 (-63026358839975) true = box26376_8_gram10_right := by decide +kernel

private def box26376_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram10_left.bind (run row26376Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box26376_8_gram11_run0 : Option (Grid 12) := box26376_8_gram11_run0Rows.map Grid.ofRows
private theorem box26376_8_gram11_run0_eq : (box26376_8_gram10_left.bind (run row26376Orientation.signs 1 0xa3b8)) = box26376_8_gram11_run0 := by decide +kernel

private theorem box26376_8_gram11_run : box26376_8_gram10_left.bind (run row26376Orientation.signs 1 0xa3b8) = box26376_8_gram11_run0 :=
  box26376_8_gram11_run0_eq

private def box26376_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram11_run0 0 0 1 11 (111962013415747) false).map Grid.toRows)
private def box26376_8_gram11_left : Option (Grid 12) := box26376_8_gram11_leftRows.map Grid.ofRows
private theorem box26376_8_gram11_left_eq : splitChild? row26376Orientation.signs box26376_8_gram11_run0 0 0 1 11 (111962013415747) false = box26376_8_gram11_left := by decide +kernel

private def box26376_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram11_run0 0 0 1 11 (111962013415747) true).map Grid.toRows)
private def box26376_8_gram11_right : Option (Grid 12) := box26376_8_gram11_rightRows.map Grid.ofRows
private theorem box26376_8_gram11_right_eq : splitChild? row26376Orientation.signs box26376_8_gram11_run0 0 0 1 11 (111962013415747) true = box26376_8_gram11_right := by decide +kernel

private def box26376_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram11_left.bind (run row26376Orientation.signs 32 0xb9a898b3b9a3ba93ba8393baa3b8b3a8b9a598a5a9b3ba93ba83a95385baa3b8b3a8ba93a953a3b8b3a8b9a5a9b3ba83ba53a3b8b3a8a395a9b3ba83ba53a395a9b3ba81ba51))).map Grid.toRows)
private def box26376_8_gram12_run0 : Option (Grid 12) := box26376_8_gram12_run0Rows.map Grid.ofRows
private theorem box26376_8_gram12_run0_eq : (box26376_8_gram11_left.bind (run row26376Orientation.signs 32 0xb9a898b3b9a3ba93ba8393baa3b8b3a8b9a598a5a9b3ba93ba83a95385baa3b8b3a8ba93a953a3b8b3a8b9a5a9b3ba83ba53a3b8b3a8a395a9b3ba83ba53a395a9b3ba81ba51)) = box26376_8_gram12_run0 := by decide +kernel

private def box26376_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram12_run0.bind (run row26376Orientation.signs 3 0xb9a898b3b9a3))).map Grid.toRows)
private def box26376_8_gram12_run32 : Option (Grid 12) := box26376_8_gram12_run32Rows.map Grid.ofRows
private theorem box26376_8_gram12_run32_eq : (box26376_8_gram12_run0.bind (run row26376Orientation.signs 3 0xb9a898b3b9a3)) = box26376_8_gram12_run32 := by decide +kernel

private theorem box26376_8_gram12_run : box26376_8_gram11_left.bind (run row26376Orientation.signs 35 0xb9a898b3b9a3ba93ba8393baa3b8b3a8b9a598a5a9b3ba93ba83a95385baa3b8b3a8ba93a953a3b8b3a8b9a5a9b3ba83ba53a3b8b3a8a395a9b3ba83ba53a395a9b3ba81ba51) = box26376_8_gram12_run32 :=
  run_from_eq row26376Orientation.signs 32 3 0xb9a898b3b9a3ba93ba8393baa3b8b3a8b9a598a5a9b3ba93ba83a95385baa3b8b3a8ba93a953a3b8b3a8b9a5a9b3ba83ba53a3b8b3a8a395a9b3ba83ba53a395a9b3ba81ba51 box26376_8_gram12_run0_eq (box26376_8_gram12_run32_eq)

def box26376_8_gram12 : Tree 12 := .close 35 0xb9a898b3b9a3ba93ba8393baa3b8b3a8b9a598a5a9b3ba93ba83a95385baa3b8b3a8ba93a953a3b8b3a8b9a5a9b3ba83ba53a3b8b3a8a395a9b3ba83ba53a395a9b3ba81ba51
private theorem box26376_8_gram12_checked : box26376_8_gram12.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box26376_8_gram12_run (by decide +kernel)

private def box26376_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram11_right.bind (run row26376Orientation.signs 24 0xb3a9a3b8b3a8ba93ba83a953a3b8ba93a953a3b8ba93a3b8b3a8b9a5a9b3ba83ba53a395a9b3ba83a3b8a395a9b3ba81))).map Grid.toRows)
private def box26376_8_gram13_run0 : Option (Grid 12) := box26376_8_gram13_run0Rows.map Grid.ofRows
private theorem box26376_8_gram13_run0_eq : (box26376_8_gram11_right.bind (run row26376Orientation.signs 24 0xb3a9a3b8b3a8ba93ba83a953a3b8ba93a953a3b8ba93a3b8b3a8b9a5a9b3ba83ba53a395a9b3ba83a3b8a395a9b3ba81)) = box26376_8_gram13_run0 := by decide +kernel

private theorem box26376_8_gram13_run : box26376_8_gram11_right.bind (run row26376Orientation.signs 24 0xb3a9a3b8b3a8ba93ba83a953a3b8ba93a953a3b8ba93a3b8b3a8b9a5a9b3ba83ba53a395a9b3ba83a3b8a395a9b3ba81) = box26376_8_gram13_run0 :=
  box26376_8_gram13_run0_eq

def box26376_8_gram13 : Tree 12 := .close 24 0xb3a9a3b8b3a8ba93ba83a953a3b8ba93a953a3b8ba93a3b8b3a8b9a5a9b3ba83ba53a395a9b3ba83a3b8a395a9b3ba81
private theorem box26376_8_gram13_checked : box26376_8_gram13.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box26376_8_gram13_run (by decide +kernel)

def box26376_8_gram11 : Tree 12 := .split 1 0xa3b8 1 11 (111962013415747) box26376_8_gram12 box26376_8_gram13
private theorem box26376_8_gram11_checked : box26376_8_gram11.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box26376_8_gram11_run box26376_8_gram11_left_eq box26376_8_gram11_right_eq box26376_8_gram12_checked box26376_8_gram13_checked

private theorem box26376_8_gram14_run : box26376_8_gram10_right.bind (run row26376Orientation.signs 0 0x0) = box26376_8_gram10_right :=
  run_from_zero row26376Orientation.signs 0 box26376_8_gram10_right

private def box26376_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram10_right 0 0 1 11 (111962013415747) false).map Grid.toRows)
private def box26376_8_gram14_left : Option (Grid 12) := box26376_8_gram14_leftRows.map Grid.ofRows
private theorem box26376_8_gram14_left_eq : splitChild? row26376Orientation.signs box26376_8_gram10_right 0 0 1 11 (111962013415747) false = box26376_8_gram14_left := by decide +kernel

private def box26376_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram10_right 0 0 1 11 (111962013415747) true).map Grid.toRows)
private def box26376_8_gram14_right : Option (Grid 12) := box26376_8_gram14_rightRows.map Grid.ofRows
private theorem box26376_8_gram14_right_eq : splitChild? row26376Orientation.signs box26376_8_gram10_right 0 0 1 11 (111962013415747) true = box26376_8_gram14_right := by decide +kernel

private def box26376_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram14_left.bind (run row26376Orientation.signs 6 0xa6b5a0b565b150b1ba81b031))).map Grid.toRows)
private def box26376_8_gram15_run0 : Option (Grid 12) := box26376_8_gram15_run0Rows.map Grid.ofRows
private theorem box26376_8_gram15_run0_eq : (box26376_8_gram14_left.bind (run row26376Orientation.signs 6 0xa6b5a0b565b150b1ba81b031)) = box26376_8_gram15_run0 := by decide +kernel

private theorem box26376_8_gram15_run : box26376_8_gram14_left.bind (run row26376Orientation.signs 6 0xa6b5a0b565b150b1ba81b031) = box26376_8_gram15_run0 :=
  box26376_8_gram15_run0_eq

private def box26376_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram15_run0 0 0 3 11 (-42628696619034) false).map Grid.toRows)
private def box26376_8_gram15_left : Option (Grid 12) := box26376_8_gram15_leftRows.map Grid.ofRows
private theorem box26376_8_gram15_left_eq : splitChild? row26376Orientation.signs box26376_8_gram15_run0 0 0 3 11 (-42628696619034) false = box26376_8_gram15_left := by decide +kernel

private def box26376_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram15_run0 0 0 3 11 (-42628696619034) true).map Grid.toRows)
private def box26376_8_gram15_right : Option (Grid 12) := box26376_8_gram15_rightRows.map Grid.ofRows
private theorem box26376_8_gram15_right_eq : splitChild? row26376Orientation.signs box26376_8_gram15_run0 0 0 3 11 (-42628696619034) true = box26376_8_gram15_right := by decide +kernel

private def box26376_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram15_left.bind (run row26376Orientation.signs 7 0xa9b1ba8181b3814384b391b3b431))).map Grid.toRows)
private def box26376_8_gram16_run0 : Option (Grid 12) := box26376_8_gram16_run0Rows.map Grid.ofRows
private theorem box26376_8_gram16_run0_eq : (box26376_8_gram15_left.bind (run row26376Orientation.signs 7 0xa9b1ba8181b3814384b391b3b431)) = box26376_8_gram16_run0 := by decide +kernel

private theorem box26376_8_gram16_run : box26376_8_gram15_left.bind (run row26376Orientation.signs 7 0xa9b1ba8181b3814384b391b3b431) = box26376_8_gram16_run0 :=
  box26376_8_gram16_run0_eq

private def box26376_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram16_run0 0 0 1 11 (98503352853221) false).map Grid.toRows)
private def box26376_8_gram16_left : Option (Grid 12) := box26376_8_gram16_leftRows.map Grid.ofRows
private theorem box26376_8_gram16_left_eq : splitChild? row26376Orientation.signs box26376_8_gram16_run0 0 0 1 11 (98503352853221) false = box26376_8_gram16_left := by decide +kernel

private def box26376_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram16_run0 0 0 1 11 (98503352853221) true).map Grid.toRows)
private def box26376_8_gram16_right : Option (Grid 12) := box26376_8_gram16_rightRows.map Grid.ofRows
private theorem box26376_8_gram16_right_eq : splitChild? row26376Orientation.signs box26376_8_gram16_run0 0 0 1 11 (98503352853221) true = box26376_8_gram16_right := by decide +kernel

private def box26376_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram16_left.bind (run row26376Orientation.signs 32 0x321021a8a29732b6b293925352b1b2618261526121b082a0b2903290321092a7a29782b6a9b392b1a0b1b261a261a651904121b0a3b891a5619496b365b3ba5396538043a9b1a6b186b1ba81b26121b0b210a1b5a39563b491b381b3b95353b1ba81ba51b431b031))).map Grid.toRows)
private def box26376_8_gram17_run0 : Option (Grid 12) := box26376_8_gram17_run0Rows.map Grid.ofRows
private theorem box26376_8_gram17_run0_eq : (box26376_8_gram16_left.bind (run row26376Orientation.signs 32 0x321021a8a29732b6b293925352b1b2618261526121b082a0b2903290321092a7a29782b6a9b392b1a0b1b261a261a651904121b0a3b891a5619496b365b3ba5396538043a9b1a6b186b1ba81b26121b0b210a1b5a39563b491b381b3b95353b1ba81ba51b431b031)) = box26376_8_gram17_run0 := by decide +kernel

private def box26376_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram17_run0.bind (run row26376Orientation.signs 20 0x321021a8a29732b6b293925352b1b2618261526121b082a0b2903290321092a7a29782b6a9b392b1))).map Grid.toRows)
private def box26376_8_gram17_run32 : Option (Grid 12) := box26376_8_gram17_run32Rows.map Grid.ofRows
private theorem box26376_8_gram17_run32_eq : (box26376_8_gram17_run0.bind (run row26376Orientation.signs 20 0x321021a8a29732b6b293925352b1b2618261526121b082a0b2903290321092a7a29782b6a9b392b1)) = box26376_8_gram17_run32 := by decide +kernel

private theorem box26376_8_gram17_run : box26376_8_gram16_left.bind (run row26376Orientation.signs 52 0x321021a8a29732b6b293925352b1b2618261526121b082a0b2903290321092a7a29782b6a9b392b1a0b1b261a261a651904121b0a3b891a5619496b365b3ba5396538043a9b1a6b186b1ba81b26121b0b210a1b5a39563b491b381b3b95353b1ba81ba51b431b031) = box26376_8_gram17_run32 :=
  run_from_eq row26376Orientation.signs 32 20 0x321021a8a29732b6b293925352b1b2618261526121b082a0b2903290321092a7a29782b6a9b392b1a0b1b261a261a651904121b0a3b891a5619496b365b3ba5396538043a9b1a6b186b1ba81b26121b0b210a1b5a39563b491b381b3b95353b1ba81ba51b431b031 box26376_8_gram17_run0_eq (box26376_8_gram17_run32_eq)

def box26376_8_gram17 : Tree 12 := .close 52 0x321021a8a29732b6b293925352b1b2618261526121b082a0b2903290321092a7a29782b6a9b392b1a0b1b261a261a651904121b0a3b891a5619496b365b3ba5396538043a9b1a6b186b1ba81b26121b0b210a1b5a39563b491b381b3b95353b1ba81ba51b431b031
private theorem box26376_8_gram17_checked : box26376_8_gram17.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box26376_8_gram17_run (by decide +kernel)

private def box26376_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram16_right.bind (run row26376Orientation.signs 16 0x98b1985385b1321085baa3b8ba53ba8121b061b5a39563b481b353b1b431b031))).map Grid.toRows)
private def box26376_8_gram18_run0 : Option (Grid 12) := box26376_8_gram18_run0Rows.map Grid.ofRows
private theorem box26376_8_gram18_run0_eq : (box26376_8_gram16_right.bind (run row26376Orientation.signs 16 0x98b1985385b1321085baa3b8ba53ba8121b061b5a39563b481b353b1b431b031)) = box26376_8_gram18_run0 := by decide +kernel

private theorem box26376_8_gram18_run : box26376_8_gram16_right.bind (run row26376Orientation.signs 16 0x98b1985385b1321085baa3b8ba53ba8121b061b5a39563b481b353b1b431b031) = box26376_8_gram18_run0 :=
  box26376_8_gram18_run0_eq

private def box26376_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram18_run0 0 0 3 11 (-52827527729505) false).map Grid.toRows)
private def box26376_8_gram18_left : Option (Grid 12) := box26376_8_gram18_leftRows.map Grid.ofRows
private theorem box26376_8_gram18_left_eq : splitChild? row26376Orientation.signs box26376_8_gram18_run0 0 0 3 11 (-52827527729505) false = box26376_8_gram18_left := by decide +kernel

private def box26376_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram18_run0 0 0 3 11 (-52827527729505) true).map Grid.toRows)
private def box26376_8_gram18_right : Option (Grid 12) := box26376_8_gram18_rightRows.map Grid.ofRows
private theorem box26376_8_gram18_right_eq : splitChild? row26376Orientation.signs box26376_8_gram18_run0 0 0 3 11 (-52827527729505) true = box26376_8_gram18_right := by decide +kernel

private def box26376_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram18_left.bind (run row26376Orientation.signs 32 0x80978043706276a187b976b971b9b7a9b798a1b5b9a5b7a571a56094a9b3a6b396b38493ba83ba53b95391439043904175a9a9b8a3b893b8b9a598a5a39563b4a9b398b385b384b3ba83ba5363b153b1b431))).map Grid.toRows)
private def box26376_8_gram19_run0 : Option (Grid 12) := box26376_8_gram19_run0Rows.map Grid.ofRows
private theorem box26376_8_gram19_run0_eq : (box26376_8_gram18_left.bind (run row26376Orientation.signs 32 0x80978043706276a187b976b971b9b7a9b798a1b5b9a5b7a571a56094a9b3a6b396b38493ba83ba53b95391439043904175a9a9b8a3b893b8b9a598a5a39563b4a9b398b385b384b3ba83ba5363b153b1b431)) = box26376_8_gram19_run0 := by decide +kernel

private def box26376_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram19_run0.bind (run row26376Orientation.signs 9 0x80978043706276a187b976b971b9b7a9b798))).map Grid.toRows)
private def box26376_8_gram19_run32 : Option (Grid 12) := box26376_8_gram19_run32Rows.map Grid.ofRows
private theorem box26376_8_gram19_run32_eq : (box26376_8_gram19_run0.bind (run row26376Orientation.signs 9 0x80978043706276a187b976b971b9b7a9b798)) = box26376_8_gram19_run32 := by decide +kernel

private theorem box26376_8_gram19_run : box26376_8_gram18_left.bind (run row26376Orientation.signs 41 0x80978043706276a187b976b971b9b7a9b798a1b5b9a5b7a571a56094a9b3a6b396b38493ba83ba53b95391439043904175a9a9b8a3b893b8b9a598a5a39563b4a9b398b385b384b3ba83ba5363b153b1b431) = box26376_8_gram19_run32 :=
  run_from_eq row26376Orientation.signs 32 9 0x80978043706276a187b976b971b9b7a9b798a1b5b9a5b7a571a56094a9b3a6b396b38493ba83ba53b95391439043904175a9a9b8a3b893b8b9a598a5a39563b4a9b398b385b384b3ba83ba5363b153b1b431 box26376_8_gram19_run0_eq (box26376_8_gram19_run32_eq)

def box26376_8_gram19 : Tree 12 := .close 41 0x80978043706276a187b976b971b9b7a9b798a1b5b9a5b7a571a56094a9b3a6b396b38493ba83ba53b95391439043904175a9a9b8a3b893b8b9a598a5a39563b4a9b398b385b384b3ba83ba5363b153b1b431
private theorem box26376_8_gram19_checked : box26376_8_gram19.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box26376_8_gram19_run (by decide +kernel)

private def box26376_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram18_right.bind (run row26376Orientation.signs 32 0xa062a0b1a681a281a0818261a621602182a082302130a6203210a297a1b5326586b365b35293804392b1a081b2615261603121b092a7a29763b4a9b365b384b391b381b380b3ba83b95363b153b1a0b1b431b031))).map Grid.toRows)
private def box26376_8_gram20_run0 : Option (Grid 12) := box26376_8_gram20_run0Rows.map Grid.ofRows
private theorem box26376_8_gram20_run0_eq : (box26376_8_gram18_right.bind (run row26376Orientation.signs 32 0xa062a0b1a681a281a0818261a621602182a082302130a6203210a297a1b5326586b365b35293804392b1a081b2615261603121b092a7a29763b4a9b365b384b391b381b380b3ba83b95363b153b1a0b1b431b031)) = box26376_8_gram20_run0 := by decide +kernel

private def box26376_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram20_run0.bind (run row26376Orientation.signs 10 0xa062a0b1a681a281a0818261a621602182a08230))).map Grid.toRows)
private def box26376_8_gram20_run32 : Option (Grid 12) := box26376_8_gram20_run32Rows.map Grid.ofRows
private theorem box26376_8_gram20_run32_eq : (box26376_8_gram20_run0.bind (run row26376Orientation.signs 10 0xa062a0b1a681a281a0818261a621602182a08230)) = box26376_8_gram20_run32 := by decide +kernel

private theorem box26376_8_gram20_run : box26376_8_gram18_right.bind (run row26376Orientation.signs 42 0xa062a0b1a681a281a0818261a621602182a082302130a6203210a297a1b5326586b365b35293804392b1a081b2615261603121b092a7a29763b4a9b365b384b391b381b380b3ba83b95363b153b1a0b1b431b031) = box26376_8_gram20_run32 :=
  run_from_eq row26376Orientation.signs 32 10 0xa062a0b1a681a281a0818261a621602182a082302130a6203210a297a1b5326586b365b35293804392b1a081b2615261603121b092a7a29763b4a9b365b384b391b381b380b3ba83b95363b153b1a0b1b431b031 box26376_8_gram20_run0_eq (box26376_8_gram20_run32_eq)

def box26376_8_gram20 : Tree 12 := .close 42 0xa062a0b1a681a281a0818261a621602182a082302130a6203210a297a1b5326586b365b35293804392b1a081b2615261603121b092a7a29763b4a9b365b384b391b381b380b3ba83b95363b153b1a0b1b431b031
private theorem box26376_8_gram20_checked : box26376_8_gram20.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box26376_8_gram20_run (by decide +kernel)

def box26376_8_gram18 : Tree 12 := .split 16 0x98b1985385b1321085baa3b8ba53ba8121b061b5a39563b481b353b1b431b031 3 11 (-52827527729505) box26376_8_gram19 box26376_8_gram20
private theorem box26376_8_gram18_checked : box26376_8_gram18.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box26376_8_gram18_run box26376_8_gram18_left_eq box26376_8_gram18_right_eq box26376_8_gram19_checked box26376_8_gram20_checked

def box26376_8_gram16 : Tree 12 := .split 7 0xa9b1ba8181b3814384b391b3b431 1 11 (98503352853221) box26376_8_gram17 box26376_8_gram18
private theorem box26376_8_gram16_checked : box26376_8_gram16.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box26376_8_gram16_run box26376_8_gram16_left_eq box26376_8_gram16_right_eq box26376_8_gram17_checked box26376_8_gram18_checked

private def box26376_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram15_right.bind (run row26376Orientation.signs 5 0x21b063b480b3b431b031))).map Grid.toRows)
private def box26376_8_gram21_run0 : Option (Grid 12) := box26376_8_gram21_run0Rows.map Grid.ofRows
private theorem box26376_8_gram21_run0_eq : (box26376_8_gram15_right.bind (run row26376Orientation.signs 5 0x21b063b480b3b431b031)) = box26376_8_gram21_run0 := by decide +kernel

private theorem box26376_8_gram21_run : box26376_8_gram15_right.bind (run row26376Orientation.signs 5 0x21b063b480b3b431b031) = box26376_8_gram21_run0 :=
  box26376_8_gram21_run0_eq

private def box26376_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram21_run0 0 0 1 11 (98503352853221) false).map Grid.toRows)
private def box26376_8_gram21_left : Option (Grid 12) := box26376_8_gram21_leftRows.map Grid.ofRows
private theorem box26376_8_gram21_left_eq : splitChild? row26376Orientation.signs box26376_8_gram21_run0 0 0 1 11 (98503352853221) false = box26376_8_gram21_left := by decide +kernel

private def box26376_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram21_run0 0 0 1 11 (98503352853221) true).map Grid.toRows)
private def box26376_8_gram21_right : Option (Grid 12) := box26376_8_gram21_rightRows.map Grid.ofRows
private theorem box26376_8_gram21_right_eq : splitChild? row26376Orientation.signs box26376_8_gram21_run0 0 0 1 11 (98503352853221) true = box26376_8_gram21_right := by decide +kernel

private def box26376_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram21_left.bind (run row26376Orientation.signs 24 0x92a7a297a9b1a2b192b1b26121402130b210321042b632b6a1b563b4619496b391b3b95363b153b1ba81b431b031b210))).map Grid.toRows)
private def box26376_8_gram22_run0 : Option (Grid 12) := box26376_8_gram22_run0Rows.map Grid.ofRows
private theorem box26376_8_gram22_run0_eq : (box26376_8_gram21_left.bind (run row26376Orientation.signs 24 0x92a7a297a9b1a2b192b1b26121402130b210321042b632b6a1b563b4619496b391b3b95363b153b1ba81b431b031b210)) = box26376_8_gram22_run0 := by decide +kernel

private theorem box26376_8_gram22_run : box26376_8_gram21_left.bind (run row26376Orientation.signs 24 0x92a7a297a9b1a2b192b1b26121402130b210321042b632b6a1b563b4619496b391b3b95363b153b1ba81b431b031b210) = box26376_8_gram22_run0 :=
  box26376_8_gram22_run0_eq

def box26376_8_gram22 : Tree 12 := .close 24 0x92a7a297a9b1a2b192b1b26121402130b210321042b632b6a1b563b4619496b391b3b95363b153b1ba81b431b031b210
private theorem box26376_8_gram22_checked : box26376_8_gram22.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box26376_8_gram22_run (by decide +kernel)

private def box26376_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram21_right.bind (run row26376Orientation.signs 23 0xa297b26121b092b1b26121b0b26121b082b3b26121b03210a9b1b261a65121b0b21061b563b491b3b953b431b031))).map Grid.toRows)
private def box26376_8_gram23_run0 : Option (Grid 12) := box26376_8_gram23_run0Rows.map Grid.ofRows
private theorem box26376_8_gram23_run0_eq : (box26376_8_gram21_right.bind (run row26376Orientation.signs 23 0xa297b26121b092b1b26121b0b26121b082b3b26121b03210a9b1b261a65121b0b21061b563b491b3b953b431b031)) = box26376_8_gram23_run0 := by decide +kernel

private theorem box26376_8_gram23_run : box26376_8_gram21_right.bind (run row26376Orientation.signs 23 0xa297b26121b092b1b26121b0b26121b082b3b26121b03210a9b1b261a65121b0b21061b563b491b3b953b431b031) = box26376_8_gram23_run0 :=
  box26376_8_gram23_run0_eq

private def box26376_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram23_run0 0 0 3 11 (-32429865508563) false).map Grid.toRows)
private def box26376_8_gram23_left : Option (Grid 12) := box26376_8_gram23_leftRows.map Grid.ofRows
private theorem box26376_8_gram23_left_eq : splitChild? row26376Orientation.signs box26376_8_gram23_run0 0 0 3 11 (-32429865508563) false = box26376_8_gram23_left := by decide +kernel

private def box26376_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram23_run0 0 0 3 11 (-32429865508563) true).map Grid.toRows)
private def box26376_8_gram23_right : Option (Grid 12) := box26376_8_gram23_rightRows.map Grid.ofRows
private theorem box26376_8_gram23_right_eq : splitChild? row26376Orientation.signs box26376_8_gram23_run0 0 0 3 11 (-32429865508563) true = box26376_8_gram23_right := by decide +kernel

private def box26376_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram23_left.bind (run row26376Orientation.signs 31 0xb06460a2a062a0b1a681a281a081ba6182616031a62160212130a29782b632b6a6b563b486b365b392b381b3b95353b1a0b182a1b261b431b03121b03210))).map Grid.toRows)
private def box26376_8_gram24_run0 : Option (Grid 12) := box26376_8_gram24_run0Rows.map Grid.ofRows
private theorem box26376_8_gram24_run0_eq : (box26376_8_gram23_left.bind (run row26376Orientation.signs 31 0xb06460a2a062a0b1a681a281a081ba6182616031a62160212130a29782b632b6a6b563b486b365b392b381b3b95353b1a0b182a1b261b431b03121b03210)) = box26376_8_gram24_run0 := by decide +kernel

private theorem box26376_8_gram24_run : box26376_8_gram23_left.bind (run row26376Orientation.signs 31 0xb06460a2a062a0b1a681a281a081ba6182616031a62160212130a29782b632b6a6b563b486b365b392b381b3b95353b1a0b182a1b261b431b03121b03210) = box26376_8_gram24_run0 :=
  box26376_8_gram24_run0_eq

def box26376_8_gram24 : Tree 12 := .close 31 0xb06460a2a062a0b1a681a281a081ba6182616031a62160212130a29782b632b6a6b563b486b365b392b381b3b95353b1a0b182a1b261b431b03121b03210
private theorem box26376_8_gram24_checked : box26376_8_gram24.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box26376_8_gram24_run (by decide +kernel)

private def box26376_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram23_right.bind (run row26376Orientation.signs 26 0x21a8a29782b6a165619496b386b365b392b386a1a681b261a6212130b210a29732b693b463b486b392b3b95353b1b431b0313210))).map Grid.toRows)
private def box26376_8_gram25_run0 : Option (Grid 12) := box26376_8_gram25_run0Rows.map Grid.ofRows
private theorem box26376_8_gram25_run0_eq : (box26376_8_gram23_right.bind (run row26376Orientation.signs 26 0x21a8a29782b6a165619496b386b365b392b386a1a681b261a6212130b210a29732b693b463b486b392b3b95353b1b431b0313210)) = box26376_8_gram25_run0 := by decide +kernel

private theorem box26376_8_gram25_run : box26376_8_gram23_right.bind (run row26376Orientation.signs 26 0x21a8a29782b6a165619496b386b365b392b386a1a681b261a6212130b210a29732b693b463b486b392b3b95353b1b431b0313210) = box26376_8_gram25_run0 :=
  box26376_8_gram25_run0_eq

def box26376_8_gram25 : Tree 12 := .close 26 0x21a8a29782b6a165619496b386b365b392b386a1a681b261a6212130b210a29732b693b463b486b392b3b95353b1b431b0313210
private theorem box26376_8_gram25_checked : box26376_8_gram25.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box26376_8_gram25_run (by decide +kernel)

def box26376_8_gram23 : Tree 12 := .split 23 0xa297b26121b092b1b26121b0b26121b082b3b26121b03210a9b1b261a65121b0b21061b563b491b3b953b431b031 3 11 (-32429865508563) box26376_8_gram24 box26376_8_gram25
private theorem box26376_8_gram23_checked : box26376_8_gram23.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box26376_8_gram23_run box26376_8_gram23_left_eq box26376_8_gram23_right_eq box26376_8_gram24_checked box26376_8_gram25_checked

def box26376_8_gram21 : Tree 12 := .split 5 0x21b063b480b3b431b031 1 11 (98503352853221) box26376_8_gram22 box26376_8_gram23
private theorem box26376_8_gram21_checked : box26376_8_gram21.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box26376_8_gram21_run box26376_8_gram21_left_eq box26376_8_gram21_right_eq box26376_8_gram22_checked box26376_8_gram23_checked

def box26376_8_gram15 : Tree 12 := .split 6 0xa6b5a0b565b150b1ba81b031 3 11 (-42628696619034) box26376_8_gram16 box26376_8_gram21
private theorem box26376_8_gram15_checked : box26376_8_gram15.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box26376_8_gram15_run box26376_8_gram15_left_eq box26376_8_gram15_right_eq box26376_8_gram16_checked box26376_8_gram21_checked

private def box26376_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram14_right.bind (run row26376Orientation.signs 19 0xb16565b1b16565b1b16565b1b16565b1b16565b16041a6b882b691b561b5b16586b1ba81b261))).map Grid.toRows)
private def box26376_8_gram26_run0 : Option (Grid 12) := box26376_8_gram26_run0Rows.map Grid.ofRows
private theorem box26376_8_gram26_run0_eq : (box26376_8_gram14_right.bind (run row26376Orientation.signs 19 0xb16565b1b16565b1b16565b1b16565b1b16565b16041a6b882b691b561b5b16586b1ba81b261)) = box26376_8_gram26_run0 := by decide +kernel

private theorem box26376_8_gram26_run : box26376_8_gram14_right.bind (run row26376Orientation.signs 19 0xb16565b1b16565b1b16565b1b16565b1b16565b16041a6b882b691b561b5b16586b1ba81b261) = box26376_8_gram26_run0 :=
  box26376_8_gram26_run0_eq

private def box26376_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram26_run0 0 0 3 11 (-42628696619034) false).map Grid.toRows)
private def box26376_8_gram26_left : Option (Grid 12) := box26376_8_gram26_leftRows.map Grid.ofRows
private theorem box26376_8_gram26_left_eq : splitChild? row26376Orientation.signs box26376_8_gram26_run0 0 0 3 11 (-42628696619034) false = box26376_8_gram26_left := by decide +kernel

private def box26376_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram26_run0 0 0 3 11 (-42628696619034) true).map Grid.toRows)
private def box26376_8_gram26_right : Option (Grid 12) := box26376_8_gram26_rightRows.map Grid.ofRows
private theorem box26376_8_gram26_right_eq : splitChild? row26376Orientation.signs box26376_8_gram26_run0 0 0 3 11 (-42628696619034) true = box26376_8_gram26_right := by decide +kernel

private def box26376_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram26_left.bind (run row26376Orientation.signs 7 0x321052612160a395a9b3a3b853b1))).map Grid.toRows)
private def box26376_8_gram27_run0 : Option (Grid 12) := box26376_8_gram27_run0Rows.map Grid.ofRows
private theorem box26376_8_gram27_run0_eq : (box26376_8_gram26_left.bind (run row26376Orientation.signs 7 0x321052612160a395a9b3a3b853b1)) = box26376_8_gram27_run0 := by decide +kernel

private theorem box26376_8_gram27_run : box26376_8_gram26_left.bind (run row26376Orientation.signs 7 0x321052612160a395a9b3a3b853b1) = box26376_8_gram27_run0 :=
  box26376_8_gram27_run0_eq

private def box26376_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram27_run0 0 0 3 11 (-52827527729505) false).map Grid.toRows)
private def box26376_8_gram27_left : Option (Grid 12) := box26376_8_gram27_leftRows.map Grid.ofRows
private theorem box26376_8_gram27_left_eq : splitChild? row26376Orientation.signs box26376_8_gram27_run0 0 0 3 11 (-52827527729505) false = box26376_8_gram27_left := by decide +kernel

private def box26376_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram27_run0 0 0 3 11 (-52827527729505) true).map Grid.toRows)
private def box26376_8_gram27_right : Option (Grid 12) := box26376_8_gram27_rightRows.map Grid.ofRows
private theorem box26376_8_gram27_right_eq : splitChild? row26376Orientation.signs box26376_8_gram27_run0 0 0 3 11 (-52827527729505) true = box26376_8_gram27_right := by decide +kernel

private def box26376_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram27_left.bind (run row26376Orientation.signs 32 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba53a65392536352a261526153413250213093b892a7a297a6b5a1b5b9a598a5a39585b354b392b35293ba83526153415041549032502130a9b8a3b8b9a5a9b398b35293ba83ba539043a6819041325092a7a297a1b5a3955293ba839143a3b893b891a892a7a297b9a598a5a9b398b385b3ba83ba538561526198412160325092a7a297a395a9b381b3ba83814350b16031a3b8a3959864a9b384b354b391b3ba83b953b04363b153b1b431))).map Grid.toRows)
private def box26376_8_gram28_run0 : Option (Grid 12) := box26376_8_gram28_run0Rows.map Grid.ofRows
private theorem box26376_8_gram28_run0_eq : (box26376_8_gram27_left.bind (run row26376Orientation.signs 32 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba53a65392536352a261526153413250213093b892a7a297a6b5a1b5b9a598a5a39585b354b392b35293ba83526153415041549032502130a9b8a3b8b9a5a9b398b35293ba83ba539043a6819041325092a7a297a1b5a3955293ba839143a3b893b891a892a7a297b9a598a5a9b398b385b3ba83ba538561526198412160325092a7a297a395a9b381b3ba83814350b16031a3b8a3959864a9b384b354b391b3ba83b953b04363b153b1b431)) = box26376_8_gram28_run0 := by decide +kernel

private def box26376_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram28_run0.bind (run row26376Orientation.signs 32 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba53a65392536352a261526153413250213093b892a7a297a6b5a1b5b9a598a5a39585b354b392b35293ba83526153415041549032502130a9b8a3b8b9a5a9b398b35293ba83ba539043a6819041325092a7a297a1b5a3955293ba839143a3b893b891a892a7a297b9a598a5))).map Grid.toRows)
private def box26376_8_gram28_run32 : Option (Grid 12) := box26376_8_gram28_run32Rows.map Grid.ofRows
private theorem box26376_8_gram28_run32_eq : (box26376_8_gram28_run0.bind (run row26376Orientation.signs 32 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba53a65392536352a261526153413250213093b892a7a297a6b5a1b5b9a598a5a39585b354b392b35293ba83526153415041549032502130a9b8a3b8b9a5a9b398b35293ba83ba539043a6819041325092a7a297a1b5a3955293ba839143a3b893b891a892a7a297b9a598a5)) = box26376_8_gram28_run32 := by decide +kernel

private def box26376_8_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram28_run32.bind (run row26376Orientation.signs 31 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba53a65392536352a261526153413250213093b892a7a297a6b5a1b5b9a598a5a39585b354b392b35293ba83))).map Grid.toRows)
private def box26376_8_gram28_run64 : Option (Grid 12) := box26376_8_gram28_run64Rows.map Grid.ofRows
private theorem box26376_8_gram28_run64_eq : (box26376_8_gram28_run32.bind (run row26376Orientation.signs 31 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba53a65392536352a261526153413250213093b892a7a297a6b5a1b5b9a598a5a39585b354b392b35293ba83)) = box26376_8_gram28_run64 := by decide +kernel

private theorem box26376_8_gram28_run : box26376_8_gram27_left.bind (run row26376Orientation.signs 95 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba53a65392536352a261526153413250213093b892a7a297a6b5a1b5b9a598a5a39585b354b392b35293ba83526153415041549032502130a9b8a3b8b9a5a9b398b35293ba83ba539043a6819041325092a7a297a1b5a3955293ba839143a3b893b891a892a7a297b9a598a5a9b398b385b3ba83ba538561526198412160325092a7a297a395a9b381b3ba83814350b16031a3b8a3959864a9b384b354b391b3ba83b953b04363b153b1b431) = box26376_8_gram28_run64 :=
  run_from_eq row26376Orientation.signs 32 63 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba53a65392536352a261526153413250213093b892a7a297a6b5a1b5b9a598a5a39585b354b392b35293ba83526153415041549032502130a9b8a3b8b9a5a9b398b35293ba83ba539043a6819041325092a7a297a1b5a3955293ba839143a3b893b891a892a7a297b9a598a5a9b398b385b3ba83ba538561526198412160325092a7a297a395a9b381b3ba83814350b16031a3b8a3959864a9b384b354b391b3ba83b953b04363b153b1b431 box26376_8_gram28_run0_eq (run_from_eq row26376Orientation.signs 32 31 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba53a65392536352a261526153413250213093b892a7a297a6b5a1b5b9a598a5a39585b354b392b35293ba83526153415041549032502130a9b8a3b8b9a5a9b398b35293ba83ba539043a6819041325092a7a297a1b5a3955293ba839143a3b893b891a892a7a297b9a598a5 box26376_8_gram28_run32_eq (box26376_8_gram28_run64_eq))

def box26376_8_gram28 : Tree 12 := .close 95 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba53a65392536352a261526153413250213093b892a7a297a6b5a1b5b9a598a5a39585b354b392b35293ba83526153415041549032502130a9b8a3b8b9a5a9b398b35293ba83ba539043a6819041325092a7a297a1b5a3955293ba839143a3b893b891a892a7a297b9a598a5a9b398b385b3ba83ba538561526198412160325092a7a297a395a9b381b3ba83814350b16031a3b8a3959864a9b384b354b391b3ba83b953b04363b153b1b431
private theorem box26376_8_gram28_checked : box26376_8_gram28.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box26376_8_gram28_run (by decide +kernel)

private def box26376_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram27_right.bind (run row26376Orientation.signs 14 0xa1b5ba83a3b8ba53a395a9b385b385b1ba818561814384b353b1b431))).map Grid.toRows)
private def box26376_8_gram29_run0 : Option (Grid 12) := box26376_8_gram29_run0Rows.map Grid.ofRows
private theorem box26376_8_gram29_run0_eq : (box26376_8_gram27_right.bind (run row26376Orientation.signs 14 0xa1b5ba83a3b8ba53a395a9b385b385b1ba818561814384b353b1b431)) = box26376_8_gram29_run0 := by decide +kernel

private theorem box26376_8_gram29_run : box26376_8_gram27_right.bind (run row26376Orientation.signs 14 0xa1b5ba83a3b8ba53a395a9b385b385b1ba818561814384b353b1b431) = box26376_8_gram29_run0 :=
  box26376_8_gram29_run0_eq

private def box26376_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram29_run0 0 0 1 11 (121109631865921) false).map Grid.toRows)
private def box26376_8_gram29_left : Option (Grid 12) := box26376_8_gram29_leftRows.map Grid.ofRows
private theorem box26376_8_gram29_left_eq : splitChild? row26376Orientation.signs box26376_8_gram29_run0 0 0 1 11 (121109631865921) false = box26376_8_gram29_left := by decide +kernel

private def box26376_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram29_run0 0 0 1 11 (121109631865921) true).map Grid.toRows)
private def box26376_8_gram29_right : Option (Grid 12) := box26376_8_gram29_rightRows.map Grid.ofRows
private theorem box26376_8_gram29_right_eq : splitChild? row26376Orientation.signs box26376_8_gram29_run0 0 0 1 11 (121109631865921) true = box26376_8_gram29_right := by decide +kernel

private def box26376_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram29_left.bind (run row26376Orientation.signs 21 0x321032b921a892a7a2979253b261a2618261526121b03250a9b381b3b953a6b186b165b153b150b1b031))).map Grid.toRows)
private def box26376_8_gram30_run0 : Option (Grid 12) := box26376_8_gram30_run0Rows.map Grid.ofRows
private theorem box26376_8_gram30_run0_eq : (box26376_8_gram29_left.bind (run row26376Orientation.signs 21 0x321032b921a892a7a2979253b261a2618261526121b03250a9b381b3b953a6b186b165b153b150b1b031)) = box26376_8_gram30_run0 := by decide +kernel

private theorem box26376_8_gram30_run : box26376_8_gram29_left.bind (run row26376Orientation.signs 21 0x321032b921a892a7a2979253b261a2618261526121b03250a9b381b3b953a6b186b165b153b150b1b031) = box26376_8_gram30_run0 :=
  box26376_8_gram30_run0_eq

def box26376_8_gram30 : Tree 12 := .close 21 0x321032b921a892a7a2979253b261a2618261526121b03250a9b381b3b953a6b186b165b153b150b1b031
private theorem box26376_8_gram30_checked : box26376_8_gram30.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box26376_8_gram30_run (by decide +kernel)

private def box26376_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram29_right.bind (run row26376Orientation.signs 32 0x21a8a29782b6a1b5a9b381b3b293ba53b953925386b153b1b261526121b0325093b892a7a29761b598a5a395b16598b493b4a9b385b381b3b953985365b153b150b1ba81b431b031))).map Grid.toRows)
private def box26376_8_gram31_run0 : Option (Grid 12) := box26376_8_gram31_run0Rows.map Grid.ofRows
private theorem box26376_8_gram31_run0_eq : (box26376_8_gram29_right.bind (run row26376Orientation.signs 32 0x21a8a29782b6a1b5a9b381b3b293ba53b953925386b153b1b261526121b0325093b892a7a29761b598a5a395b16598b493b4a9b385b381b3b953985365b153b150b1ba81b431b031)) = box26376_8_gram31_run0 := by decide +kernel

private def box26376_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram31_run0.bind (run row26376Orientation.signs 4 0x21a8a29782b6a1b5))).map Grid.toRows)
private def box26376_8_gram31_run32 : Option (Grid 12) := box26376_8_gram31_run32Rows.map Grid.ofRows
private theorem box26376_8_gram31_run32_eq : (box26376_8_gram31_run0.bind (run row26376Orientation.signs 4 0x21a8a29782b6a1b5)) = box26376_8_gram31_run32 := by decide +kernel

private theorem box26376_8_gram31_run : box26376_8_gram29_right.bind (run row26376Orientation.signs 36 0x21a8a29782b6a1b5a9b381b3b293ba53b953925386b153b1b261526121b0325093b892a7a29761b598a5a395b16598b493b4a9b385b381b3b953985365b153b150b1ba81b431b031) = box26376_8_gram31_run32 :=
  run_from_eq row26376Orientation.signs 32 4 0x21a8a29782b6a1b5a9b381b3b293ba53b953925386b153b1b261526121b0325093b892a7a29761b598a5a395b16598b493b4a9b385b381b3b953985365b153b150b1ba81b431b031 box26376_8_gram31_run0_eq (box26376_8_gram31_run32_eq)

def box26376_8_gram31 : Tree 12 := .close 36 0x21a8a29782b6a1b5a9b381b3b293ba53b953925386b153b1b261526121b0325093b892a7a29761b598a5a395b16598b493b4a9b385b381b3b953985365b153b150b1ba81b431b031
private theorem box26376_8_gram31_checked : box26376_8_gram31.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box26376_8_gram31_run (by decide +kernel)

def box26376_8_gram29 : Tree 12 := .split 14 0xa1b5ba83a3b8ba53a395a9b385b385b1ba818561814384b353b1b431 1 11 (121109631865921) box26376_8_gram30 box26376_8_gram31
private theorem box26376_8_gram29_checked : box26376_8_gram29.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box26376_8_gram29_run box26376_8_gram29_left_eq box26376_8_gram29_right_eq box26376_8_gram30_checked box26376_8_gram31_checked

def box26376_8_gram27 : Tree 12 := .split 7 0x321052612160a395a9b3a3b853b1 3 11 (-52827527729505) box26376_8_gram28 box26376_8_gram29
private theorem box26376_8_gram27_checked : box26376_8_gram27.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram26_left = true :=
  Tree.checkToFrom_split_eq box26376_8_gram27_run box26376_8_gram27_left_eq box26376_8_gram27_right_eq box26376_8_gram28_checked box26376_8_gram29_checked

private theorem box26376_8_gram32_run : box26376_8_gram26_right.bind (run row26376Orientation.signs 0 0x0) = box26376_8_gram26_right :=
  run_from_zero row26376Orientation.signs 0 box26376_8_gram26_right

private def box26376_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram26_right 0 0 3 11 (-32429865508563) false).map Grid.toRows)
private def box26376_8_gram32_left : Option (Grid 12) := box26376_8_gram32_leftRows.map Grid.ofRows
private theorem box26376_8_gram32_left_eq : splitChild? row26376Orientation.signs box26376_8_gram26_right 0 0 3 11 (-32429865508563) false = box26376_8_gram32_left := by decide +kernel

private def box26376_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram26_right 0 0 3 11 (-32429865508563) true).map Grid.toRows)
private def box26376_8_gram32_right : Option (Grid 12) := box26376_8_gram32_rightRows.map Grid.ofRows
private theorem box26376_8_gram32_right_eq : splitChild? row26376Orientation.signs box26376_8_gram26_right 0 0 3 11 (-32429865508563) true = box26376_8_gram32_right := by decide +kernel

private def box26376_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram32_left.bind (run row26376Orientation.signs 5 0x81b3814384b3b431b031))).map Grid.toRows)
private def box26376_8_gram33_run0 : Option (Grid 12) := box26376_8_gram33_run0Rows.map Grid.ofRows
private theorem box26376_8_gram33_run0_eq : (box26376_8_gram32_left.bind (run row26376Orientation.signs 5 0x81b3814384b3b431b031)) = box26376_8_gram33_run0 := by decide +kernel

private theorem box26376_8_gram33_run : box26376_8_gram32_left.bind (run row26376Orientation.signs 5 0x81b3814384b3b431b031) = box26376_8_gram33_run0 :=
  box26376_8_gram33_run0_eq

private def box26376_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram33_run0 0 0 1 11 (120959036290559) false).map Grid.toRows)
private def box26376_8_gram33_left : Option (Grid 12) := box26376_8_gram33_leftRows.map Grid.ofRows
private theorem box26376_8_gram33_left_eq : splitChild? row26376Orientation.signs box26376_8_gram33_run0 0 0 1 11 (120959036290559) false = box26376_8_gram33_left := by decide +kernel

private def box26376_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram33_run0 0 0 1 11 (120959036290559) true).map Grid.toRows)
private def box26376_8_gram33_right : Option (Grid 12) := box26376_8_gram33_rightRows.map Grid.ofRows
private theorem box26376_8_gram33_right_eq : splitChild? row26376Orientation.signs box26376_8_gram33_run0 0 0 1 11 (120959036290559) true = box26376_8_gram33_right := by decide +kernel

private def box26376_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram33_left.bind (run row26376Orientation.signs 19 0xa297a9b392b3a281b261826121b0321092a7a3b581b3b953a9b186b153b1ba81b261b03121b0))).map Grid.toRows)
private def box26376_8_gram34_run0 : Option (Grid 12) := box26376_8_gram34_run0Rows.map Grid.ofRows
private theorem box26376_8_gram34_run0_eq : (box26376_8_gram33_left.bind (run row26376Orientation.signs 19 0xa297a9b392b3a281b261826121b0321092a7a3b581b3b953a9b186b153b1ba81b261b03121b0)) = box26376_8_gram34_run0 := by decide +kernel

private theorem box26376_8_gram34_run : box26376_8_gram33_left.bind (run row26376Orientation.signs 19 0xa297a9b392b3a281b261826121b0321092a7a3b581b3b953a9b186b153b1ba81b261b03121b0) = box26376_8_gram34_run0 :=
  box26376_8_gram34_run0_eq

def box26376_8_gram34 : Tree 12 := .close 19 0xa297a9b392b3a281b261826121b0321092a7a3b581b3b953a9b186b153b1ba81b261b03121b0
private theorem box26376_8_gram34_checked : box26376_8_gram34.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box26376_8_gram34_run (by decide +kernel)

private def box26376_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram33_right.bind (run row26376Orientation.signs 27 0x321032b921a892a7a29782b6a9b386b192b1ba81a281b261826121b0a3b8a1b561b5b16593b491b381b3b95365b153b1ba81b431b031))).map Grid.toRows)
private def box26376_8_gram35_run0 : Option (Grid 12) := box26376_8_gram35_run0Rows.map Grid.ofRows
private theorem box26376_8_gram35_run0_eq : (box26376_8_gram33_right.bind (run row26376Orientation.signs 27 0x321032b921a892a7a29782b6a9b386b192b1ba81a281b261826121b0a3b8a1b561b5b16593b491b381b3b95365b153b1ba81b431b031)) = box26376_8_gram35_run0 := by decide +kernel

private theorem box26376_8_gram35_run : box26376_8_gram33_right.bind (run row26376Orientation.signs 27 0x321032b921a892a7a29782b6a9b386b192b1ba81a281b261826121b0a3b8a1b561b5b16593b491b381b3b95365b153b1ba81b431b031) = box26376_8_gram35_run0 :=
  box26376_8_gram35_run0_eq

def box26376_8_gram35 : Tree 12 := .close 27 0x321032b921a892a7a29782b6a9b386b192b1ba81a281b261826121b0a3b8a1b561b5b16593b491b381b3b95365b153b1ba81b431b031
private theorem box26376_8_gram35_checked : box26376_8_gram35.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box26376_8_gram35_run (by decide +kernel)

def box26376_8_gram33 : Tree 12 := .split 5 0x81b3814384b3b431b031 1 11 (120959036290559) box26376_8_gram34 box26376_8_gram35
private theorem box26376_8_gram33_checked : box26376_8_gram33.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box26376_8_gram33_run box26376_8_gram33_left_eq box26376_8_gram33_right_eq box26376_8_gram34_checked box26376_8_gram35_checked

private def box26376_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram32_right.bind (run row26376Orientation.signs 32 0xa094a96496b3a093a48390a2a492a972a062a681a081a361a261a04142316031a6212130321042b932b9a3b892a7a297a495a095a16554b392b3a972a9b186a1a681ba61b261a2619041a62160212180321092a7a297a16565b392b391b3a483b95381438043a082a9b163b153b150b186a182a1a681b261a2618261a62121803210a297a365b165a16565b384b392b3a9b163b153b186a1a681b2618261b431a6212180321092a7a29742b6b165a16592b3b261a2618261a62121803210a29765b392b391b3b95381438043a9b163b153b182a1a681b261826121803210a29784b392b382b391b3b953b2618261b43121803210b16565b381438043a9b163b1826121b063b484b391b380b353b1b431b031))).map Grid.toRows)
private def box26376_8_gram36_run0 : Option (Grid 12) := box26376_8_gram36_run0Rows.map Grid.ofRows
private theorem box26376_8_gram36_run0_eq : (box26376_8_gram32_right.bind (run row26376Orientation.signs 32 0xa094a96496b3a093a48390a2a492a972a062a681a081a361a261a04142316031a6212130321042b932b9a3b892a7a297a495a095a16554b392b3a972a9b186a1a681ba61b261a2619041a62160212180321092a7a297a16565b392b391b3a483b95381438043a082a9b163b153b150b186a182a1a681b261a2618261a62121803210a297a365b165a16565b384b392b3a9b163b153b186a1a681b2618261b431a6212180321092a7a29742b6b165a16592b3b261a2618261a62121803210a29765b392b391b3b95381438043a9b163b153b182a1a681b261826121803210a29784b392b382b391b3b953b2618261b43121803210b16565b381438043a9b163b1826121b063b484b391b380b353b1b431b031)) = box26376_8_gram36_run0 := by decide +kernel

private def box26376_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram36_run0.bind (run row26376Orientation.signs 32 0xa094a96496b3a093a48390a2a492a972a062a681a081a361a261a04142316031a6212130321042b932b9a3b892a7a297a495a095a16554b392b3a972a9b186a1a681ba61b261a2619041a62160212180321092a7a297a16565b392b391b3a483b95381438043a082a9b163b153b150b186a182a1a681b261a2618261a62121803210a297a365b165a16565b384b392b3a9b163b153b186a1a681b2618261b431a6212180321092a7a29742b6b165a16592b3b261a2618261a62121803210a29765b392b391b3b95381438043a9b163b153b1))).map Grid.toRows)
private def box26376_8_gram36_run32 : Option (Grid 12) := box26376_8_gram36_run32Rows.map Grid.ofRows
private theorem box26376_8_gram36_run32_eq : (box26376_8_gram36_run0.bind (run row26376Orientation.signs 32 0xa094a96496b3a093a48390a2a492a972a062a681a081a361a261a04142316031a6212130321042b932b9a3b892a7a297a495a095a16554b392b3a972a9b186a1a681ba61b261a2619041a62160212180321092a7a297a16565b392b391b3a483b95381438043a082a9b163b153b150b186a182a1a681b261a2618261a62121803210a297a365b165a16565b384b392b3a9b163b153b186a1a681b2618261b431a6212180321092a7a29742b6b165a16592b3b261a2618261a62121803210a29765b392b391b3b95381438043a9b163b153b1)) = box26376_8_gram36_run32 := by decide +kernel

private def box26376_8_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram36_run32.bind (run row26376Orientation.signs 32 0xa094a96496b3a093a48390a2a492a972a062a681a081a361a261a04142316031a6212130321042b932b9a3b892a7a297a495a095a16554b392b3a972a9b186a1a681ba61b261a2619041a62160212180321092a7a297a16565b392b391b3a483b95381438043a082a9b163b153b150b186a182a1a681b261a2618261a62121803210a297a365b165a16565b384b392b3a9b1))).map Grid.toRows)
private def box26376_8_gram36_run64 : Option (Grid 12) := box26376_8_gram36_run64Rows.map Grid.ofRows
private theorem box26376_8_gram36_run64_eq : (box26376_8_gram36_run32.bind (run row26376Orientation.signs 32 0xa094a96496b3a093a48390a2a492a972a062a681a081a361a261a04142316031a6212130321042b932b9a3b892a7a297a495a095a16554b392b3a972a9b186a1a681ba61b261a2619041a62160212180321092a7a297a16565b392b391b3a483b95381438043a082a9b163b153b150b186a182a1a681b261a2618261a62121803210a297a365b165a16565b384b392b3a9b1)) = box26376_8_gram36_run64 := by decide +kernel

private def box26376_8_gram36_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram36_run64.bind (run row26376Orientation.signs 32 0xa094a96496b3a093a48390a2a492a972a062a681a081a361a261a04142316031a6212130321042b932b9a3b892a7a297a495a095a16554b392b3a972a9b186a1a681ba61b261a2619041a621602121803210))).map Grid.toRows)
private def box26376_8_gram36_run96 : Option (Grid 12) := box26376_8_gram36_run96Rows.map Grid.ofRows
private theorem box26376_8_gram36_run96_eq : (box26376_8_gram36_run64.bind (run row26376Orientation.signs 32 0xa094a96496b3a093a48390a2a492a972a062a681a081a361a261a04142316031a6212130321042b932b9a3b892a7a297a495a095a16554b392b3a972a9b186a1a681ba61b261a2619041a621602121803210)) = box26376_8_gram36_run96 := by decide +kernel

private def box26376_8_gram36_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram36_run96.bind (run row26376Orientation.signs 9 0xa094a96496b3a093a48390a2a492a972a062))).map Grid.toRows)
private def box26376_8_gram36_run128 : Option (Grid 12) := box26376_8_gram36_run128Rows.map Grid.ofRows
private theorem box26376_8_gram36_run128_eq : (box26376_8_gram36_run96.bind (run row26376Orientation.signs 9 0xa094a96496b3a093a48390a2a492a972a062)) = box26376_8_gram36_run128 := by decide +kernel

private theorem box26376_8_gram36_run : box26376_8_gram32_right.bind (run row26376Orientation.signs 137 0xa094a96496b3a093a48390a2a492a972a062a681a081a361a261a04142316031a6212130321042b932b9a3b892a7a297a495a095a16554b392b3a972a9b186a1a681ba61b261a2619041a62160212180321092a7a297a16565b392b391b3a483b95381438043a082a9b163b153b150b186a182a1a681b261a2618261a62121803210a297a365b165a16565b384b392b3a9b163b153b186a1a681b2618261b431a6212180321092a7a29742b6b165a16592b3b261a2618261a62121803210a29765b392b391b3b95381438043a9b163b153b182a1a681b261826121803210a29784b392b382b391b3b953b2618261b43121803210b16565b381438043a9b163b1826121b063b484b391b380b353b1b431b031) = box26376_8_gram36_run128 :=
  run_from_eq row26376Orientation.signs 32 105 0xa094a96496b3a093a48390a2a492a972a062a681a081a361a261a04142316031a6212130321042b932b9a3b892a7a297a495a095a16554b392b3a972a9b186a1a681ba61b261a2619041a62160212180321092a7a297a16565b392b391b3a483b95381438043a082a9b163b153b150b186a182a1a681b261a2618261a62121803210a297a365b165a16565b384b392b3a9b163b153b186a1a681b2618261b431a6212180321092a7a29742b6b165a16592b3b261a2618261a62121803210a29765b392b391b3b95381438043a9b163b153b182a1a681b261826121803210a29784b392b382b391b3b953b2618261b43121803210b16565b381438043a9b163b1826121b063b484b391b380b353b1b431b031 box26376_8_gram36_run0_eq (run_from_eq row26376Orientation.signs 32 73 0xa094a96496b3a093a48390a2a492a972a062a681a081a361a261a04142316031a6212130321042b932b9a3b892a7a297a495a095a16554b392b3a972a9b186a1a681ba61b261a2619041a62160212180321092a7a297a16565b392b391b3a483b95381438043a082a9b163b153b150b186a182a1a681b261a2618261a62121803210a297a365b165a16565b384b392b3a9b163b153b186a1a681b2618261b431a6212180321092a7a29742b6b165a16592b3b261a2618261a62121803210a29765b392b391b3b95381438043a9b163b153b1 box26376_8_gram36_run32_eq (run_from_eq row26376Orientation.signs 32 41 0xa094a96496b3a093a48390a2a492a972a062a681a081a361a261a04142316031a6212130321042b932b9a3b892a7a297a495a095a16554b392b3a972a9b186a1a681ba61b261a2619041a62160212180321092a7a297a16565b392b391b3a483b95381438043a082a9b163b153b150b186a182a1a681b261a2618261a62121803210a297a365b165a16565b384b392b3a9b1 box26376_8_gram36_run64_eq (run_from_eq row26376Orientation.signs 32 9 0xa094a96496b3a093a48390a2a492a972a062a681a081a361a261a04142316031a6212130321042b932b9a3b892a7a297a495a095a16554b392b3a972a9b186a1a681ba61b261a2619041a621602121803210 box26376_8_gram36_run96_eq (box26376_8_gram36_run128_eq))))

def box26376_8_gram36 : Tree 12 := .close 137 0xa094a96496b3a093a48390a2a492a972a062a681a081a361a261a04142316031a6212130321042b932b9a3b892a7a297a495a095a16554b392b3a972a9b186a1a681ba61b261a2619041a62160212180321092a7a297a16565b392b391b3a483b95381438043a082a9b163b153b150b186a182a1a681b261a2618261a62121803210a297a365b165a16565b384b392b3a9b163b153b186a1a681b2618261b431a6212180321092a7a29742b6b165a16592b3b261a2618261a62121803210a29765b392b391b3b95381438043a9b163b153b182a1a681b261826121803210a29784b392b382b391b3b953b2618261b43121803210b16565b381438043a9b163b1826121b063b484b391b380b353b1b431b031
private theorem box26376_8_gram36_checked : box26376_8_gram36.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box26376_8_gram36_run (by decide +kernel)

def box26376_8_gram32 : Tree 12 := .split 0 0x0 3 11 (-32429865508563) box26376_8_gram33 box26376_8_gram36
private theorem box26376_8_gram32_checked : box26376_8_gram32.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram26_right = true :=
  Tree.checkToFrom_split_eq box26376_8_gram32_run box26376_8_gram32_left_eq box26376_8_gram32_right_eq box26376_8_gram33_checked box26376_8_gram36_checked

def box26376_8_gram26 : Tree 12 := .split 19 0xb16565b1b16565b1b16565b1b16565b1b16565b16041a6b882b691b561b5b16586b1ba81b261 3 11 (-42628696619034) box26376_8_gram27 box26376_8_gram32
private theorem box26376_8_gram26_checked : box26376_8_gram26.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box26376_8_gram26_run box26376_8_gram26_left_eq box26376_8_gram26_right_eq box26376_8_gram27_checked box26376_8_gram32_checked

def box26376_8_gram14 : Tree 12 := .split 0 0x0 1 11 (111962013415747) box26376_8_gram15 box26376_8_gram26
private theorem box26376_8_gram14_checked : box26376_8_gram14.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box26376_8_gram14_run box26376_8_gram14_left_eq box26376_8_gram14_right_eq box26376_8_gram15_checked box26376_8_gram26_checked

def box26376_8_gram10 : Tree 12 := .split 2 0xba81b041 3 11 (-63026358839975) box26376_8_gram11 box26376_8_gram14
theorem box26376_8_gram10_checked : box26376_8_gram10.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box26376_8_gram10_run box26376_8_gram10_left_eq box26376_8_gram10_right_eq box26376_8_gram11_checked box26376_8_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
