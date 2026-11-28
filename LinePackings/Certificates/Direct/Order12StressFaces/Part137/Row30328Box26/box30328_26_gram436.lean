module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram430_right.bind (run row30328Orientation.signs 32 0xa051a1b0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0b0a5a051a0b5a152b052b2512150))).map Grid.toRows)
private def box30328_26_gram436_run0 : Option (Grid 12) := box30328_26_gram436_run0Rows.map Grid.ofRows
private theorem box30328_26_gram436_run0_eq : (box30328_26_gram430_right.bind (run row30328Orientation.signs 32 0xa051a1b0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0b0a5a051a0b5a152b052b2512150)) = box30328_26_gram436_run0 := by decide +kernel

private def box30328_26_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram436_run0.bind (run row30328Orientation.signs 17 0xa051a1b0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a072b5a0b571a5b0a5b052))).map Grid.toRows)
private def box30328_26_gram436_run32 : Option (Grid 12) := box30328_26_gram436_run32Rows.map Grid.ofRows
private theorem box30328_26_gram436_run32_eq : (box30328_26_gram436_run0.bind (run row30328Orientation.signs 17 0xa051a1b0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a072b5a0b571a5b0a5b052)) = box30328_26_gram436_run32 := by decide +kernel

private theorem box30328_26_gram436_run : box30328_26_gram430_right.bind (run row30328Orientation.signs 49 0xa051a1b0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0b0a5a051a0b5a152b052b2512150) = box30328_26_gram436_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0xa051a1b0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0b0a5a051a0b5a152b052b2512150 box30328_26_gram436_run0_eq (box30328_26_gram436_run32_eq)

private def box30328_26_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram436_run32 0 0 0 7 (61637225061036) false).map Grid.toRows)
private def box30328_26_gram436_left : Option (Grid 12) := box30328_26_gram436_leftRows.map Grid.ofRows
private theorem box30328_26_gram436_left_eq : splitChild? row30328Orientation.signs box30328_26_gram436_run32 0 0 0 7 (61637225061036) false = box30328_26_gram436_left := by decide +kernel

private def box30328_26_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram436_run32 0 0 0 7 (61637225061036) true).map Grid.toRows)
private def box30328_26_gram436_right : Option (Grid 12) := box30328_26_gram436_rightRows.map Grid.ofRows
private theorem box30328_26_gram436_right_eq : splitChild? row30328Orientation.signs box30328_26_gram436_run32 0 0 0 7 (61637225061036) true = box30328_26_gram436_right := by decide +kernel

private def box30328_26_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram436_left.bind (run row30328Orientation.signs 32 0x63b8b3a786736370607272a0a051a1b0a072b052b071a051a1b071b0b2a072a0a2b5b1a5a072b052b071a051a1b071b0b2a072a0b370a2b5b1a58753a072b052b071a051a1b071b0b2a0a2b5b1a5a072b052a051a1b0b2a072a0b071a051a1b071b0a2b5b1a5a072b052b071a051a1b071b0b2a072a0a2b5b1a56372a072b052b071a051a1b071b0b2a072a0a3703270a072b052b271b071a051a1b072a053707120))).map Grid.toRows)
private def box30328_26_gram437_run0 : Option (Grid 12) := box30328_26_gram437_run0Rows.map Grid.ofRows
private theorem box30328_26_gram437_run0_eq : (box30328_26_gram436_left.bind (run row30328Orientation.signs 32 0x63b8b3a786736370607272a0a051a1b0a072b052b071a051a1b071b0b2a072a0a2b5b1a5a072b052b071a051a1b071b0b2a072a0b370a2b5b1a58753a072b052b071a051a1b071b0b2a0a2b5b1a5a072b052a051a1b0b2a072a0b071a051a1b071b0a2b5b1a5a072b052b071a051a1b071b0b2a072a0a2b5b1a56372a072b052b071a051a1b071b0b2a072a0a3703270a072b052b271b071a051a1b072a053707120)) = box30328_26_gram437_run0 := by decide +kernel

private def box30328_26_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram437_run0.bind (run row30328Orientation.signs 32 0x63b8b3a786736370607272a0a051a1b0a072b052b071a051a1b071b0b2a072a0a2b5b1a5a072b052b071a051a1b071b0b2a072a0b370a2b5b1a58753a072b052b071a051a1b071b0b2a0a2b5b1a5a072b052a051a1b0b2a072a0b071a051a1b071b0))).map Grid.toRows)
private def box30328_26_gram437_run32 : Option (Grid 12) := box30328_26_gram437_run32Rows.map Grid.ofRows
private theorem box30328_26_gram437_run32_eq : (box30328_26_gram437_run0.bind (run row30328Orientation.signs 32 0x63b8b3a786736370607272a0a051a1b0a072b052b071a051a1b071b0b2a072a0a2b5b1a5a072b052b071a051a1b071b0b2a072a0b370a2b5b1a58753a072b052b071a051a1b071b0b2a0a2b5b1a5a072b052a051a1b0b2a072a0b071a051a1b071b0)) = box30328_26_gram437_run32 := by decide +kernel

private def box30328_26_gram437_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram437_run32.bind (run row30328Orientation.signs 17 0x63b8b3a786736370607272a0a051a1b0a072b052b071a051a1b071b0b2a072a0a2b5))).map Grid.toRows)
private def box30328_26_gram437_run64 : Option (Grid 12) := box30328_26_gram437_run64Rows.map Grid.ofRows
private theorem box30328_26_gram437_run64_eq : (box30328_26_gram437_run32.bind (run row30328Orientation.signs 17 0x63b8b3a786736370607272a0a051a1b0a072b052b071a051a1b071b0b2a072a0a2b5)) = box30328_26_gram437_run64 := by decide +kernel

private theorem box30328_26_gram437_run : box30328_26_gram436_left.bind (run row30328Orientation.signs 81 0x63b8b3a786736370607272a0a051a1b0a072b052b071a051a1b071b0b2a072a0a2b5b1a5a072b052b071a051a1b071b0b2a072a0b370a2b5b1a58753a072b052b071a051a1b071b0b2a0a2b5b1a5a072b052a051a1b0b2a072a0b071a051a1b071b0a2b5b1a5a072b052b071a051a1b071b0b2a072a0a2b5b1a56372a072b052b071a051a1b071b0b2a072a0a3703270a072b052b271b071a051a1b072a053707120) = box30328_26_gram437_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x63b8b3a786736370607272a0a051a1b0a072b052b071a051a1b071b0b2a072a0a2b5b1a5a072b052b071a051a1b071b0b2a072a0b370a2b5b1a58753a072b052b071a051a1b071b0b2a0a2b5b1a5a072b052a051a1b0b2a072a0b071a051a1b071b0a2b5b1a5a072b052b071a051a1b071b0b2a072a0a2b5b1a56372a072b052b071a051a1b071b0b2a072a0a3703270a072b052b271b071a051a1b072a053707120 box30328_26_gram437_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x63b8b3a786736370607272a0a051a1b0a072b052b071a051a1b071b0b2a072a0a2b5b1a5a072b052b071a051a1b071b0b2a072a0b370a2b5b1a58753a072b052b071a051a1b071b0b2a0a2b5b1a5a072b052a051a1b0b2a072a0b071a051a1b071b0 box30328_26_gram437_run32_eq (box30328_26_gram437_run64_eq))

private def box30328_26_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram437_run64 0 0 5 7 (-157834064921689) false).map Grid.toRows)
private def box30328_26_gram437_left : Option (Grid 12) := box30328_26_gram437_leftRows.map Grid.ofRows
private theorem box30328_26_gram437_left_eq : splitChild? row30328Orientation.signs box30328_26_gram437_run64 0 0 5 7 (-157834064921689) false = box30328_26_gram437_left := by decide +kernel

private def box30328_26_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram437_run64 0 0 5 7 (-157834064921689) true).map Grid.toRows)
private def box30328_26_gram437_right : Option (Grid 12) := box30328_26_gram437_rightRows.map Grid.ofRows
private theorem box30328_26_gram437_right_eq : splitChild? row30328Orientation.signs box30328_26_gram437_run64 0 0 5 7 (-157834064921689) true = box30328_26_gram437_right := by decide +kernel

private def box30328_26_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram437_left.bind (run row30328Orientation.signs 32 0x91849872917281728732321082b692a68673825397a2a6b06370317063b881b731b7b3a782b692a6a2b5b1a58673a672a372a07260727152b052a051a6b0a1b0b2a03270b310721063b831b7b3a7a2b5b1a52175b052b271b0717251a051a1b072b5b1a571a5ba7587535370))).map Grid.toRows)
private def box30328_26_gram438_run0 : Option (Grid 12) := box30328_26_gram438_run0Rows.map Grid.ofRows
private theorem box30328_26_gram438_run0_eq : (box30328_26_gram437_left.bind (run row30328Orientation.signs 32 0x91849872917281728732321082b692a68673825397a2a6b06370317063b881b731b7b3a782b692a6a2b5b1a58673a672a372a07260727152b052a051a6b0a1b0b2a03270b310721063b831b7b3a7a2b5b1a52175b052b271b0717251a051a1b072b5b1a571a5ba7587535370)) = box30328_26_gram438_run0 := by decide +kernel

private def box30328_26_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram438_run0.bind (run row30328Orientation.signs 22 0x91849872917281728732321082b692a68673825397a2a6b06370317063b881b731b7b3a782b692a6a2b5b1a5))).map Grid.toRows)
private def box30328_26_gram438_run32 : Option (Grid 12) := box30328_26_gram438_run32Rows.map Grid.ofRows
private theorem box30328_26_gram438_run32_eq : (box30328_26_gram438_run0.bind (run row30328Orientation.signs 22 0x91849872917281728732321082b692a68673825397a2a6b06370317063b881b731b7b3a782b692a6a2b5b1a5)) = box30328_26_gram438_run32 := by decide +kernel

private theorem box30328_26_gram438_run : box30328_26_gram437_left.bind (run row30328Orientation.signs 54 0x91849872917281728732321082b692a68673825397a2a6b06370317063b881b731b7b3a782b692a6a2b5b1a58673a672a372a07260727152b052a051a6b0a1b0b2a03270b310721063b831b7b3a7a2b5b1a52175b052b271b0717251a051a1b072b5b1a571a5ba7587535370) = box30328_26_gram438_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x91849872917281728732321082b692a68673825397a2a6b06370317063b881b731b7b3a782b692a6a2b5b1a58673a672a372a07260727152b052a051a6b0a1b0b2a03270b310721063b831b7b3a7a2b5b1a52175b052b271b0717251a051a1b072b5b1a571a5ba7587535370 box30328_26_gram438_run0_eq (box30328_26_gram438_run32_eq)

def box30328_26_gram438 : Tree 12 := .close 54 0x91849872917281728732321082b692a68673825397a2a6b06370317063b881b731b7b3a782b692a6a2b5b1a58673a672a372a07260727152b052a051a6b0a1b0b2a03270b310721063b831b7b3a7a2b5b1a52175b052b271b0717251a051a1b072b5b1a571a5ba7587535370
private theorem box30328_26_gram438_checked : box30328_26_gram438.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram437_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram438_run (by decide +kernel)

private def box30328_26_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram437_right.bind (run row30328Orientation.signs 32 0x918498729172817287328730321082b686738073825397a280a2a832a05187b0a1b071b082a072a0a3703170531063b8a8b7b3a782b680b692a6a2b586738073a8533172a0726072b052b071a05187b0a6b0a1b071b0b2a0a37063703270b3105310721063b8217580a23172a0726072b052b271b0717251a05171b082a032702170a8b7b3a782b6a2b572b5b1a571a5ba75b275a17586738073a8538753b05271b0b2a0b370a3705370))).map Grid.toRows)
private def box30328_26_gram439_run0 : Option (Grid 12) := box30328_26_gram439_run0Rows.map Grid.ofRows
private theorem box30328_26_gram439_run0_eq : (box30328_26_gram437_right.bind (run row30328Orientation.signs 32 0x918498729172817287328730321082b686738073825397a280a2a832a05187b0a1b071b082a072a0a3703170531063b8a8b7b3a782b680b692a6a2b586738073a8533172a0726072b052b071a05187b0a6b0a1b071b0b2a0a37063703270b3105310721063b8217580a23172a0726072b052b271b0717251a05171b082a032702170a8b7b3a782b6a2b572b5b1a571a5ba75b275a17586738073a8538753b05271b0b2a0b370a3705370)) = box30328_26_gram439_run0 := by decide +kernel

private def box30328_26_gram439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram439_run0.bind (run row30328Orientation.signs 32 0x918498729172817287328730321082b686738073825397a280a2a832a05187b0a1b071b082a072a0a3703170531063b8a8b7b3a782b680b692a6a2b586738073a8533172a0726072b052b071a05187b0a6b0a1b071b0b2a0a37063703270b3105310721063b8217580a2))).map Grid.toRows)
private def box30328_26_gram439_run32 : Option (Grid 12) := box30328_26_gram439_run32Rows.map Grid.ofRows
private theorem box30328_26_gram439_run32_eq : (box30328_26_gram439_run0.bind (run row30328Orientation.signs 32 0x918498729172817287328730321082b686738073825397a280a2a832a05187b0a1b071b082a072a0a3703170531063b8a8b7b3a782b680b692a6a2b586738073a8533172a0726072b052b071a05187b0a6b0a1b071b0b2a0a37063703270b3105310721063b8217580a2)) = box30328_26_gram439_run32 := by decide +kernel

private def box30328_26_gram439_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram439_run32.bind (run row30328Orientation.signs 21 0x918498729172817287328730321082b686738073825397a280a2a832a05187b0a1b071b082a072a0a370))).map Grid.toRows)
private def box30328_26_gram439_run64 : Option (Grid 12) := box30328_26_gram439_run64Rows.map Grid.ofRows
private theorem box30328_26_gram439_run64_eq : (box30328_26_gram439_run32.bind (run row30328Orientation.signs 21 0x918498729172817287328730321082b686738073825397a280a2a832a05187b0a1b071b082a072a0a370)) = box30328_26_gram439_run64 := by decide +kernel

private theorem box30328_26_gram439_run : box30328_26_gram437_right.bind (run row30328Orientation.signs 85 0x918498729172817287328730321082b686738073825397a280a2a832a05187b0a1b071b082a072a0a3703170531063b8a8b7b3a782b680b692a6a2b586738073a8533172a0726072b052b071a05187b0a6b0a1b071b0b2a0a37063703270b3105310721063b8217580a23172a0726072b052b271b0717251a05171b082a032702170a8b7b3a782b6a2b572b5b1a571a5ba75b275a17586738073a8538753b05271b0b2a0b370a3705370) = box30328_26_gram439_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0x918498729172817287328730321082b686738073825397a280a2a832a05187b0a1b071b082a072a0a3703170531063b8a8b7b3a782b680b692a6a2b586738073a8533172a0726072b052b071a05187b0a6b0a1b071b0b2a0a37063703270b3105310721063b8217580a23172a0726072b052b271b0717251a05171b082a032702170a8b7b3a782b6a2b572b5b1a571a5ba75b275a17586738073a8538753b05271b0b2a0b370a3705370 box30328_26_gram439_run0_eq (run_from_eq row30328Orientation.signs 32 21 0x918498729172817287328730321082b686738073825397a280a2a832a05187b0a1b071b082a072a0a3703170531063b8a8b7b3a782b680b692a6a2b586738073a8533172a0726072b052b071a05187b0a6b0a1b071b0b2a0a37063703270b3105310721063b8217580a2 box30328_26_gram439_run32_eq (box30328_26_gram439_run64_eq))

def box30328_26_gram439 : Tree 12 := .close 85 0x918498729172817287328730321082b686738073825397a280a2a832a05187b0a1b071b082a072a0a3703170531063b8a8b7b3a782b680b692a6a2b586738073a8533172a0726072b052b071a05187b0a6b0a1b071b0b2a0a37063703270b3105310721063b8217580a23172a0726072b052b271b0717251a05171b082a032702170a8b7b3a782b6a2b572b5b1a571a5ba75b275a17586738073a8538753b05271b0b2a0b370a3705370
private theorem box30328_26_gram439_checked : box30328_26_gram439.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram437_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram439_run (by decide +kernel)

def box30328_26_gram437 : Tree 12 := .split 81 0x63b8b3a786736370607272a0a051a1b0a072b052b071a051a1b071b0b2a072a0a2b5b1a5a072b052b071a051a1b071b0b2a072a0b370a2b5b1a58753a072b052b071a051a1b071b0b2a0a2b5b1a5a072b052a051a1b0b2a072a0b071a051a1b071b0a2b5b1a5a072b052b071a051a1b071b0b2a072a0a2b5b1a56372a072b052b071a051a1b071b0b2a072a0a3703270a072b052b271b071a051a1b072a053707120 5 7 (-157834064921689) box30328_26_gram438 box30328_26_gram439
private theorem box30328_26_gram437_checked : box30328_26_gram437.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram436_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram437_run box30328_26_gram437_left_eq box30328_26_gram437_right_eq box30328_26_gram438_checked box30328_26_gram439_checked

private def box30328_26_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram436_right.bind (run row30328Orientation.signs 13 0x82a08670a8b782738073a8538753637260725370327072507150))).map Grid.toRows)
private def box30328_26_gram440_run0 : Option (Grid 12) := box30328_26_gram440_run0Rows.map Grid.ofRows
private theorem box30328_26_gram440_run0_eq : (box30328_26_gram436_right.bind (run row30328Orientation.signs 13 0x82a08670a8b782738073a8538753637260725370327072507150)) = box30328_26_gram440_run0 := by decide +kernel

private theorem box30328_26_gram440_run : box30328_26_gram436_right.bind (run row30328Orientation.signs 13 0x82a08670a8b782738073a8538753637260725370327072507150) = box30328_26_gram440_run0 :=
  box30328_26_gram440_run0_eq

private def box30328_26_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram440_run0 0 0 5 7 (-157834064921689) false).map Grid.toRows)
private def box30328_26_gram440_left : Option (Grid 12) := box30328_26_gram440_leftRows.map Grid.ofRows
private theorem box30328_26_gram440_left_eq : splitChild? row30328Orientation.signs box30328_26_gram440_run0 0 0 5 7 (-157834064921689) false = box30328_26_gram440_left := by decide +kernel

private def box30328_26_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram440_run0 0 0 5 7 (-157834064921689) true).map Grid.toRows)
private def box30328_26_gram440_right : Option (Grid 12) := box30328_26_gram440_rightRows.map Grid.ofRows
private theorem box30328_26_gram440_right_eq : splitChild? row30328Orientation.signs box30328_26_gram440_run0 0 0 5 7 (-157834064921689) true = box30328_26_gram440_right := by decide +kernel

private def box30328_26_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram440_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram441_run0 : Option (Grid 12) := box30328_26_gram441_run0Rows.map Grid.ofRows
private theorem box30328_26_gram441_run0_eq : (box30328_26_gram440_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram441_run0 := by decide +kernel

private theorem box30328_26_gram441_run : box30328_26_gram440_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram441_run0 :=
  box30328_26_gram441_run0_eq

def box30328_26_gram441 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram441_checked : box30328_26_gram441.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram440_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram441_run (by decide +kernel)

private def box30328_26_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram440_right.bind (run row30328Orientation.signs 32 0x8052853282a0a280a82085203210a8b782b6328586738073a8538753825380a2a8328732a0516370317087305310321063b8b3a782b6a2b5867380a2a372a172a07260727152a832b2717251a05132703170b31063b8b3a782b6a2b5b1a58673a853a372a17231727152b052b271b071725163703270317063b8b3a7a2b5b1a52175a372a17260727152b271725172b5b3a5b1a571a5ba7587535370))).map Grid.toRows)
private def box30328_26_gram442_run0 : Option (Grid 12) := box30328_26_gram442_run0Rows.map Grid.ofRows
private theorem box30328_26_gram442_run0_eq : (box30328_26_gram440_right.bind (run row30328Orientation.signs 32 0x8052853282a0a280a82085203210a8b782b6328586738073a8538753825380a2a8328732a0516370317087305310321063b8b3a782b6a2b5867380a2a372a172a07260727152a832b2717251a05132703170b31063b8b3a782b6a2b5b1a58673a853a372a17231727152b052b271b071725163703270317063b8b3a7a2b5b1a52175a372a17260727152b271725172b5b3a5b1a571a5ba7587535370)) = box30328_26_gram442_run0 := by decide +kernel

private def box30328_26_gram442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram442_run0.bind (run row30328Orientation.signs 32 0x8052853282a0a280a82085203210a8b782b6328586738073a8538753825380a2a8328732a0516370317087305310321063b8b3a782b6a2b5867380a2a372a172a07260727152a832b2717251a05132703170b31063b8b3a782b6a2b5))).map Grid.toRows)
private def box30328_26_gram442_run32 : Option (Grid 12) := box30328_26_gram442_run32Rows.map Grid.ofRows
private theorem box30328_26_gram442_run32_eq : (box30328_26_gram442_run0.bind (run row30328Orientation.signs 32 0x8052853282a0a280a82085203210a8b782b6328586738073a8538753825380a2a8328732a0516370317087305310321063b8b3a782b6a2b5867380a2a372a172a07260727152a832b2717251a05132703170b31063b8b3a782b6a2b5)) = box30328_26_gram442_run32 := by decide +kernel

private def box30328_26_gram442_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram442_run32.bind (run row30328Orientation.signs 14 0x8052853282a0a280a82085203210a8b782b6328586738073a8538753))).map Grid.toRows)
private def box30328_26_gram442_run64 : Option (Grid 12) := box30328_26_gram442_run64Rows.map Grid.ofRows
private theorem box30328_26_gram442_run64_eq : (box30328_26_gram442_run32.bind (run row30328Orientation.signs 14 0x8052853282a0a280a82085203210a8b782b6328586738073a8538753)) = box30328_26_gram442_run64 := by decide +kernel

private theorem box30328_26_gram442_run : box30328_26_gram440_right.bind (run row30328Orientation.signs 78 0x8052853282a0a280a82085203210a8b782b6328586738073a8538753825380a2a8328732a0516370317087305310321063b8b3a782b6a2b5867380a2a372a172a07260727152a832b2717251a05132703170b31063b8b3a782b6a2b5b1a58673a853a372a17231727152b052b271b071725163703270317063b8b3a7a2b5b1a52175a372a17260727152b271725172b5b3a5b1a571a5ba7587535370) = box30328_26_gram442_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x8052853282a0a280a82085203210a8b782b6328586738073a8538753825380a2a8328732a0516370317087305310321063b8b3a782b6a2b5867380a2a372a172a07260727152a832b2717251a05132703170b31063b8b3a782b6a2b5b1a58673a853a372a17231727152b052b271b071725163703270317063b8b3a7a2b5b1a52175a372a17260727152b271725172b5b3a5b1a571a5ba7587535370 box30328_26_gram442_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x8052853282a0a280a82085203210a8b782b6328586738073a8538753825380a2a8328732a0516370317087305310321063b8b3a782b6a2b5867380a2a372a172a07260727152a832b2717251a05132703170b31063b8b3a782b6a2b5 box30328_26_gram442_run32_eq (box30328_26_gram442_run64_eq))

def box30328_26_gram442 : Tree 12 := .close 78 0x8052853282a0a280a82085203210a8b782b6328586738073a8538753825380a2a8328732a0516370317087305310321063b8b3a782b6a2b5867380a2a372a172a07260727152a832b2717251a05132703170b31063b8b3a782b6a2b5b1a58673a853a372a17231727152b052b271b071725163703270317063b8b3a7a2b5b1a52175a372a17260727152b271725172b5b3a5b1a571a5ba7587535370
private theorem box30328_26_gram442_checked : box30328_26_gram442.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram440_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram442_run (by decide +kernel)

def box30328_26_gram440 : Tree 12 := .split 13 0x82a08670a8b782738073a8538753637260725370327072507150 5 7 (-157834064921689) box30328_26_gram441 box30328_26_gram442
private theorem box30328_26_gram440_checked : box30328_26_gram440.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram436_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram440_run box30328_26_gram440_left_eq box30328_26_gram440_right_eq box30328_26_gram441_checked box30328_26_gram442_checked

def box30328_26_gram436 : Tree 12 := .split 49 0xa051a1b0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0b0a5a051a0b5a152b052b2512150 0 7 (61637225061036) box30328_26_gram437 box30328_26_gram440
theorem box30328_26_gram436_checked : box30328_26_gram436.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram430_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram436_run box30328_26_gram436_left_eq box30328_26_gram436_right_eq box30328_26_gram437_checked box30328_26_gram440_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
