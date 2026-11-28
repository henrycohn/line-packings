module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_24_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram473_right.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_24_gram485_run0 : Option (Grid 12) := box30328_24_gram485_run0Rows.map Grid.ofRows
private theorem box30328_24_gram485_run0_eq : (box30328_24_gram473_right.bind (run row30328Orientation.signs 1 0x6052)) = box30328_24_gram485_run0 := by decide +kernel

private theorem box30328_24_gram485_run : box30328_24_gram473_right.bind (run row30328Orientation.signs 1 0x6052) = box30328_24_gram485_run0 :=
  box30328_24_gram485_run0_eq

private def box30328_24_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram485_run0 0 0 0 7 (72042579107136) false).map Grid.toRows)
private def box30328_24_gram485_left : Option (Grid 12) := box30328_24_gram485_leftRows.map Grid.ofRows
private theorem box30328_24_gram485_left_eq : splitChild? row30328Orientation.signs box30328_24_gram485_run0 0 0 0 7 (72042579107136) false = box30328_24_gram485_left := by decide +kernel

private def box30328_24_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram485_run0 0 0 0 7 (72042579107136) true).map Grid.toRows)
private def box30328_24_gram485_right : Option (Grid 12) := box30328_24_gram485_rightRows.map Grid.ofRows
private theorem box30328_24_gram485_right_eq : splitChild? row30328Orientation.signs box30328_24_gram485_run0 0 0 0 7 (72042579107136) true = box30328_24_gram485_right := by decide +kernel

private theorem box30328_24_gram486_run : box30328_24_gram485_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram485_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram485_left

private def box30328_24_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram485_left 0 0 5 7 (-87830858226638) false).map Grid.toRows)
private def box30328_24_gram486_left : Option (Grid 12) := box30328_24_gram486_leftRows.map Grid.ofRows
private theorem box30328_24_gram486_left_eq : splitChild? row30328Orientation.signs box30328_24_gram485_left 0 0 5 7 (-87830858226638) false = box30328_24_gram486_left := by decide +kernel

private def box30328_24_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram485_left 0 0 5 7 (-87830858226638) true).map Grid.toRows)
private def box30328_24_gram486_right : Option (Grid 12) := box30328_24_gram486_rightRows.map Grid.ofRows
private theorem box30328_24_gram486_right_eq : splitChild? row30328Orientation.signs box30328_24_gram485_left 0 0 5 7 (-87830858226638) true = box30328_24_gram486_right := by decide +kernel

private def box30328_24_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram486_left.bind (run row30328Orientation.signs 5 0x605265b7b2a6a6b5ba75))).map Grid.toRows)
private def box30328_24_gram487_run0 : Option (Grid 12) := box30328_24_gram487_run0Rows.map Grid.ofRows
private theorem box30328_24_gram487_run0_eq : (box30328_24_gram486_left.bind (run row30328Orientation.signs 5 0x605265b7b2a6a6b5ba75)) = box30328_24_gram487_run0 := by decide +kernel

private theorem box30328_24_gram487_run : box30328_24_gram486_left.bind (run row30328Orientation.signs 5 0x605265b7b2a6a6b5ba75) = box30328_24_gram487_run0 :=
  box30328_24_gram487_run0_eq

private def box30328_24_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram487_run0 0 0 0 5 (185678623163833) false).map Grid.toRows)
private def box30328_24_gram487_left : Option (Grid 12) := box30328_24_gram487_leftRows.map Grid.ofRows
private theorem box30328_24_gram487_left_eq : splitChild? row30328Orientation.signs box30328_24_gram487_run0 0 0 0 5 (185678623163833) false = box30328_24_gram487_left := by decide +kernel

private def box30328_24_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram487_run0 0 0 0 5 (185678623163833) true).map Grid.toRows)
private def box30328_24_gram487_right : Option (Grid 12) := box30328_24_gram487_rightRows.map Grid.ofRows
private theorem box30328_24_gram487_right_eq : splitChild? row30328Orientation.signs box30328_24_gram487_run0 0 0 0 5 (185678623163833) true = box30328_24_gram487_right := by decide +kernel

private def box30328_24_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram487_left.bind (run row30328Orientation.signs 11 0x6051657061707650652071a5a1656152605265702150))).map Grid.toRows)
private def box30328_24_gram488_run0 : Option (Grid 12) := box30328_24_gram488_run0Rows.map Grid.ofRows
private theorem box30328_24_gram488_run0_eq : (box30328_24_gram487_left.bind (run row30328Orientation.signs 11 0x6051657061707650652071a5a1656152605265702150)) = box30328_24_gram488_run0 := by decide +kernel

private theorem box30328_24_gram488_run : box30328_24_gram487_left.bind (run row30328Orientation.signs 11 0x6051657061707650652071a5a1656152605265702150) = box30328_24_gram488_run0 :=
  box30328_24_gram488_run0_eq

def box30328_24_gram488 : Tree 12 := .close 11 0x6051657061707650652071a5a1656152605265702150
private theorem box30328_24_gram488_checked : box30328_24_gram488.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram487_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram488_run (by decide +kernel)

private def box30328_24_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram487_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_24_gram489_run0 : Option (Grid 12) := box30328_24_gram489_run0Rows.map Grid.ofRows
private theorem box30328_24_gram489_run0_eq : (box30328_24_gram487_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_24_gram489_run0 := by decide +kernel

private theorem box30328_24_gram489_run : box30328_24_gram487_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_24_gram489_run0 :=
  box30328_24_gram489_run0_eq

private def box30328_24_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram489_run0 0 0 0 7 (49315370295797) false).map Grid.toRows)
private def box30328_24_gram489_left : Option (Grid 12) := box30328_24_gram489_leftRows.map Grid.ofRows
private theorem box30328_24_gram489_left_eq : splitChild? row30328Orientation.signs box30328_24_gram489_run0 0 0 0 7 (49315370295797) false = box30328_24_gram489_left := by decide +kernel

private def box30328_24_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram489_run0 0 0 0 7 (49315370295797) true).map Grid.toRows)
private def box30328_24_gram489_right : Option (Grid 12) := box30328_24_gram489_rightRows.map Grid.ofRows
private theorem box30328_24_gram489_right_eq : splitChild? row30328Orientation.signs box30328_24_gram489_run0 0 0 0 7 (49315370295797) true = box30328_24_gram489_right := by decide +kernel

private def box30328_24_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram489_left.bind (run row30328Orientation.signs 5 0x76506520506260526570))).map Grid.toRows)
private def box30328_24_gram490_run0 : Option (Grid 12) := box30328_24_gram490_run0Rows.map Grid.ofRows
private theorem box30328_24_gram490_run0_eq : (box30328_24_gram489_left.bind (run row30328Orientation.signs 5 0x76506520506260526570)) = box30328_24_gram490_run0 := by decide +kernel

private theorem box30328_24_gram490_run : box30328_24_gram489_left.bind (run row30328Orientation.signs 5 0x76506520506260526570) = box30328_24_gram490_run0 :=
  box30328_24_gram490_run0_eq

def box30328_24_gram490 : Tree 12 := .close 5 0x76506520506260526570
private theorem box30328_24_gram490_checked : box30328_24_gram490.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram489_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram490_run (by decide +kernel)

private theorem box30328_24_gram491_run : box30328_24_gram489_right.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram489_right :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram489_right

private def box30328_24_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram489_right 0 0 5 7 (-106843893819365) false).map Grid.toRows)
private def box30328_24_gram491_left : Option (Grid 12) := box30328_24_gram491_leftRows.map Grid.ofRows
private theorem box30328_24_gram491_left_eq : splitChild? row30328Orientation.signs box30328_24_gram489_right 0 0 5 7 (-106843893819365) false = box30328_24_gram491_left := by decide +kernel

private def box30328_24_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram489_right 0 0 5 7 (-106843893819365) true).map Grid.toRows)
private def box30328_24_gram491_right : Option (Grid 12) := box30328_24_gram491_rightRows.map Grid.ofRows
private theorem box30328_24_gram491_right_eq : splitChild? row30328Orientation.signs box30328_24_gram489_right 0 0 5 7 (-106843893819365) true = box30328_24_gram491_right := by decide +kernel

private def box30328_24_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram491_left.bind (run row30328Orientation.signs 32 0x63b8b3768675b275a175876565726072b07171b072a063706372a0726072b052b0713270b27572a0a051a17571b0b052b27572a0a072a0514051a15254b1b0712170b1a571a5a152b05221707120a2b572b571a5a152b3a7b2a672a6a6b5a2b5ba75))).map Grid.toRows)
private def box30328_24_gram492_run0 : Option (Grid 12) := box30328_24_gram492_run0Rows.map Grid.ofRows
private theorem box30328_24_gram492_run0_eq : (box30328_24_gram491_left.bind (run row30328Orientation.signs 32 0x63b8b3768675b275a175876565726072b07171b072a063706372a0726072b052b0713270b27572a0a051a17571b0b052b27572a0a072a0514051a15254b1b0712170b1a571a5a152b05221707120a2b572b571a5a152b3a7b2a672a6a6b5a2b5ba75)) = box30328_24_gram492_run0 := by decide +kernel

private def box30328_24_gram492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram492_run0.bind (run row30328Orientation.signs 17 0x63b8b3768675b275a175876565726072b07171b072a063706372a0726072b052b071))).map Grid.toRows)
private def box30328_24_gram492_run32 : Option (Grid 12) := box30328_24_gram492_run32Rows.map Grid.ofRows
private theorem box30328_24_gram492_run32_eq : (box30328_24_gram492_run0.bind (run row30328Orientation.signs 17 0x63b8b3768675b275a175876565726072b07171b072a063706372a0726072b052b071)) = box30328_24_gram492_run32 := by decide +kernel

private theorem box30328_24_gram492_run : box30328_24_gram491_left.bind (run row30328Orientation.signs 49 0x63b8b3768675b275a175876565726072b07171b072a063706372a0726072b052b0713270b27572a0a051a17571b0b052b27572a0a072a0514051a15254b1b0712170b1a571a5a152b05221707120a2b572b571a5a152b3a7b2a672a6a6b5a2b5ba75) = box30328_24_gram492_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x63b8b3768675b275a175876565726072b07171b072a063706372a0726072b052b0713270b27572a0a051a17571b0b052b27572a0a072a0514051a15254b1b0712170b1a571a5a152b05221707120a2b572b571a5a152b3a7b2a672a6a6b5a2b5ba75 box30328_24_gram492_run0_eq (box30328_24_gram492_run32_eq)

private def box30328_24_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram492_run32 0 0 0 5 (197042227569503) false).map Grid.toRows)
private def box30328_24_gram492_left : Option (Grid 12) := box30328_24_gram492_leftRows.map Grid.ofRows
private theorem box30328_24_gram492_left_eq : splitChild? row30328Orientation.signs box30328_24_gram492_run32 0 0 0 5 (197042227569503) false = box30328_24_gram492_left := by decide +kernel

private def box30328_24_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram492_run32 0 0 0 5 (197042227569503) true).map Grid.toRows)
private def box30328_24_gram492_right : Option (Grid 12) := box30328_24_gram492_rightRows.map Grid.ofRows
private theorem box30328_24_gram492_right_eq : splitChild? row30328Orientation.signs box30328_24_gram492_run32 0 0 0 5 (197042227569503) true = box30328_24_gram492_right := by decide +kernel

private def box30328_24_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram492_left.bind (run row30328Orientation.signs 3 0x217072502150))).map Grid.toRows)
private def box30328_24_gram493_run0 : Option (Grid 12) := box30328_24_gram493_run0Rows.map Grid.ofRows
private theorem box30328_24_gram493_run0_eq : (box30328_24_gram492_left.bind (run row30328Orientation.signs 3 0x217072502150)) = box30328_24_gram493_run0 := by decide +kernel

private theorem box30328_24_gram493_run : box30328_24_gram492_left.bind (run row30328Orientation.signs 3 0x217072502150) = box30328_24_gram493_run0 :=
  box30328_24_gram493_run0_eq

def box30328_24_gram493 : Tree 12 := .close 3 0x217072502150
private theorem box30328_24_gram493_checked : box30328_24_gram493.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram492_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram493_run (by decide +kernel)

private def box30328_24_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram492_right.bind (run row30328Orientation.signs 32 0x7492748274629271427172a0768074806470217072508730712042a9728591847083807397a274a280a2a4827482a87281726072875242a1a05182a072a0a4808730a8b798b682b6a1758673807380a2a072875271b082a072a0873063b8a8b782b64296b3768673807380a28752b052a05182a072a06370873063b8a8b782b692a6b376b275a17587658673807380a26572a07260728752a051a6b071b082a072a0421063b8a8b782b6b376a17586738073b052a05171b063702150))).map Grid.toRows)
private def box30328_24_gram494_run0 : Option (Grid 12) := box30328_24_gram494_run0Rows.map Grid.ofRows
private theorem box30328_24_gram494_run0_eq : (box30328_24_gram492_right.bind (run row30328Orientation.signs 32 0x7492748274629271427172a0768074806470217072508730712042a9728591847083807397a274a280a2a4827482a87281726072875242a1a05182a072a0a4808730a8b798b682b6a1758673807380a2a072875271b082a072a0873063b8a8b782b64296b3768673807380a28752b052a05182a072a06370873063b8a8b782b692a6b376b275a17587658673807380a26572a07260728752a051a6b071b082a072a0421063b8a8b782b6b376a17586738073b052a05171b063702150)) = box30328_24_gram494_run0 := by decide +kernel

private def box30328_24_gram494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram494_run0.bind (run row30328Orientation.signs 32 0x7492748274629271427172a0768074806470217072508730712042a9728591847083807397a274a280a2a4827482a87281726072875242a1a05182a072a0a4808730a8b798b682b6a1758673807380a2a072875271b082a072a0873063b8a8b782b64296b3768673807380a28752b052a05182a072a06370873063b8))).map Grid.toRows)
private def box30328_24_gram494_run32 : Option (Grid 12) := box30328_24_gram494_run32Rows.map Grid.ofRows
private theorem box30328_24_gram494_run32_eq : (box30328_24_gram494_run0.bind (run row30328Orientation.signs 32 0x7492748274629271427172a0768074806470217072508730712042a9728591847083807397a274a280a2a4827482a87281726072875242a1a05182a072a0a4808730a8b798b682b6a1758673807380a2a072875271b082a072a0873063b8a8b782b64296b3768673807380a28752b052a05182a072a06370873063b8)) = box30328_24_gram494_run32 := by decide +kernel

private def box30328_24_gram494_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram494_run32.bind (run row30328Orientation.signs 30 0x7492748274629271427172a0768074806470217072508730712042a9728591847083807397a274a280a2a4827482a87281726072875242a1a05182a0))).map Grid.toRows)
private def box30328_24_gram494_run64 : Option (Grid 12) := box30328_24_gram494_run64Rows.map Grid.ofRows
private theorem box30328_24_gram494_run64_eq : (box30328_24_gram494_run32.bind (run row30328Orientation.signs 30 0x7492748274629271427172a0768074806470217072508730712042a9728591847083807397a274a280a2a4827482a87281726072875242a1a05182a0)) = box30328_24_gram494_run64 := by decide +kernel

private theorem box30328_24_gram494_run : box30328_24_gram492_right.bind (run row30328Orientation.signs 94 0x7492748274629271427172a0768074806470217072508730712042a9728591847083807397a274a280a2a4827482a87281726072875242a1a05182a072a0a4808730a8b798b682b6a1758673807380a2a072875271b082a072a0873063b8a8b782b64296b3768673807380a28752b052a05182a072a06370873063b8a8b782b692a6b376b275a17587658673807380a26572a07260728752a051a6b071b082a072a0421063b8a8b782b6b376a17586738073b052a05171b063702150) = box30328_24_gram494_run64 :=
  run_from_eq row30328Orientation.signs 32 62 0x7492748274629271427172a0768074806470217072508730712042a9728591847083807397a274a280a2a4827482a87281726072875242a1a05182a072a0a4808730a8b798b682b6a1758673807380a2a072875271b082a072a0873063b8a8b782b64296b3768673807380a28752b052a05182a072a06370873063b8a8b782b692a6b376b275a17587658673807380a26572a07260728752a051a6b071b082a072a0421063b8a8b782b6b376a17586738073b052a05171b063702150 box30328_24_gram494_run0_eq (run_from_eq row30328Orientation.signs 32 30 0x7492748274629271427172a0768074806470217072508730712042a9728591847083807397a274a280a2a4827482a87281726072875242a1a05182a072a0a4808730a8b798b682b6a1758673807380a2a072875271b082a072a0873063b8a8b782b64296b3768673807380a28752b052a05182a072a06370873063b8 box30328_24_gram494_run32_eq (box30328_24_gram494_run64_eq))

def box30328_24_gram494 : Tree 12 := .close 94 0x7492748274629271427172a0768074806470217072508730712042a9728591847083807397a274a280a2a4827482a87281726072875242a1a05182a072a0a4808730a8b798b682b6a1758673807380a2a072875271b082a072a0873063b8a8b782b64296b3768673807380a28752b052a05182a072a06370873063b8a8b782b692a6b376b275a17587658673807380a26572a07260728752a051a6b071b082a072a0421063b8a8b782b6b376a17586738073b052a05171b063702150
private theorem box30328_24_gram494_checked : box30328_24_gram494.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram492_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram494_run (by decide +kernel)

def box30328_24_gram492 : Tree 12 := .split 49 0x63b8b3768675b275a175876565726072b07171b072a063706372a0726072b052b0713270b27572a0a051a17571b0b052b27572a0a072a0514051a15254b1b0712170b1a571a5a152b05221707120a2b572b571a5a152b3a7b2a672a6a6b5a2b5ba75 0 5 (197042227569503) box30328_24_gram493 box30328_24_gram494
private theorem box30328_24_gram492_checked : box30328_24_gram492.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram491_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram492_run box30328_24_gram492_left_eq box30328_24_gram492_right_eq box30328_24_gram493_checked box30328_24_gram494_checked

private def box30328_24_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram491_right.bind (run row30328Orientation.signs 5 0x76506520506260526570))).map Grid.toRows)
private def box30328_24_gram495_run0 : Option (Grid 12) := box30328_24_gram495_run0Rows.map Grid.ofRows
private theorem box30328_24_gram495_run0_eq : (box30328_24_gram491_right.bind (run row30328Orientation.signs 5 0x76506520506260526570)) = box30328_24_gram495_run0 := by decide +kernel

private theorem box30328_24_gram495_run : box30328_24_gram491_right.bind (run row30328Orientation.signs 5 0x76506520506260526570) = box30328_24_gram495_run0 :=
  box30328_24_gram495_run0_eq

def box30328_24_gram495 : Tree 12 := .close 5 0x76506520506260526570
private theorem box30328_24_gram495_checked : box30328_24_gram495.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram491_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram495_run (by decide +kernel)

def box30328_24_gram491 : Tree 12 := .split 0 0x0 5 7 (-106843893819365) box30328_24_gram492 box30328_24_gram495
private theorem box30328_24_gram491_checked : box30328_24_gram491.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram489_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram491_run box30328_24_gram491_left_eq box30328_24_gram491_right_eq box30328_24_gram492_checked box30328_24_gram495_checked

def box30328_24_gram489 : Tree 12 := .split 1 0x2150 0 7 (49315370295797) box30328_24_gram490 box30328_24_gram491
private theorem box30328_24_gram489_checked : box30328_24_gram489.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram487_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram489_run box30328_24_gram489_left_eq box30328_24_gram489_right_eq box30328_24_gram490_checked box30328_24_gram491_checked

def box30328_24_gram487 : Tree 12 := .split 5 0x605265b7b2a6a6b5ba75 0 5 (185678623163833) box30328_24_gram488 box30328_24_gram489
private theorem box30328_24_gram487_checked : box30328_24_gram487.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram486_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram487_run box30328_24_gram487_left_eq box30328_24_gram487_right_eq box30328_24_gram488_checked box30328_24_gram489_checked

private def box30328_24_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram486_right.bind (run row30328Orientation.signs 3 0x607550626570))).map Grid.toRows)
private def box30328_24_gram496_run0 : Option (Grid 12) := box30328_24_gram496_run0Rows.map Grid.ofRows
private theorem box30328_24_gram496_run0_eq : (box30328_24_gram486_right.bind (run row30328Orientation.signs 3 0x607550626570)) = box30328_24_gram496_run0 := by decide +kernel

private theorem box30328_24_gram496_run : box30328_24_gram486_right.bind (run row30328Orientation.signs 3 0x607550626570) = box30328_24_gram496_run0 :=
  box30328_24_gram496_run0_eq

def box30328_24_gram496 : Tree 12 := .close 3 0x607550626570
private theorem box30328_24_gram496_checked : box30328_24_gram496.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram486_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram496_run (by decide +kernel)

def box30328_24_gram486 : Tree 12 := .split 0 0x0 5 7 (-87830858226638) box30328_24_gram487 box30328_24_gram496
private theorem box30328_24_gram486_checked : box30328_24_gram486.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram485_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram486_run box30328_24_gram486_left_eq box30328_24_gram486_right_eq box30328_24_gram487_checked box30328_24_gram496_checked

private def box30328_24_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram485_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_24_gram497_run0 : Option (Grid 12) := box30328_24_gram497_run0Rows.map Grid.ofRows
private theorem box30328_24_gram497_run0_eq : (box30328_24_gram485_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_24_gram497_run0 := by decide +kernel

private theorem box30328_24_gram497_run : box30328_24_gram485_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_24_gram497_run0 :=
  box30328_24_gram497_run0_eq

private def box30328_24_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram497_run0 0 0 5 7 (-87830858226638) false).map Grid.toRows)
private def box30328_24_gram497_left : Option (Grid 12) := box30328_24_gram497_leftRows.map Grid.ofRows
private theorem box30328_24_gram497_left_eq : splitChild? row30328Orientation.signs box30328_24_gram497_run0 0 0 5 7 (-87830858226638) false = box30328_24_gram497_left := by decide +kernel

private def box30328_24_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram497_run0 0 0 5 7 (-87830858226638) true).map Grid.toRows)
private def box30328_24_gram497_right : Option (Grid 12) := box30328_24_gram497_rightRows.map Grid.ofRows
private theorem box30328_24_gram497_right_eq : splitChild? row30328Orientation.signs box30328_24_gram497_run0 0 0 5 7 (-87830858226638) true = box30328_24_gram497_right := by decide +kernel

private def box30328_24_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram497_left.bind (run row30328Orientation.signs 9 0xb2a672a672b58765a6b765b7b2a6a6b5ba75))).map Grid.toRows)
private def box30328_24_gram498_run0 : Option (Grid 12) := box30328_24_gram498_run0Rows.map Grid.ofRows
private theorem box30328_24_gram498_run0_eq : (box30328_24_gram497_left.bind (run row30328Orientation.signs 9 0xb2a672a672b58765a6b765b7b2a6a6b5ba75)) = box30328_24_gram498_run0 := by decide +kernel

private theorem box30328_24_gram498_run : box30328_24_gram497_left.bind (run row30328Orientation.signs 9 0xb2a672a672b58765a6b765b7b2a6a6b5ba75) = box30328_24_gram498_run0 :=
  box30328_24_gram498_run0_eq

private def box30328_24_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram498_run0 0 0 0 5 (185678623163833) false).map Grid.toRows)
private def box30328_24_gram498_left : Option (Grid 12) := box30328_24_gram498_leftRows.map Grid.ofRows
private theorem box30328_24_gram498_left_eq : splitChild? row30328Orientation.signs box30328_24_gram498_run0 0 0 0 5 (185678623163833) false = box30328_24_gram498_left := by decide +kernel

private def box30328_24_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram498_run0 0 0 0 5 (185678623163833) true).map Grid.toRows)
private def box30328_24_gram498_right : Option (Grid 12) := box30328_24_gram498_rightRows.map Grid.ofRows
private theorem box30328_24_gram498_right_eq : splitChild? row30328Orientation.signs box30328_24_gram498_run0 0 0 0 5 (185678623163833) true = box30328_24_gram498_right := by decide +kernel

private def box30328_24_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram498_left.bind (run row30328Orientation.signs 3 0xb05260522150))).map Grid.toRows)
private def box30328_24_gram499_run0 : Option (Grid 12) := box30328_24_gram499_run0Rows.map Grid.ofRows
private theorem box30328_24_gram499_run0_eq : (box30328_24_gram498_left.bind (run row30328Orientation.signs 3 0xb05260522150)) = box30328_24_gram499_run0 := by decide +kernel

private theorem box30328_24_gram499_run : box30328_24_gram498_left.bind (run row30328Orientation.signs 3 0xb05260522150) = box30328_24_gram499_run0 :=
  box30328_24_gram499_run0_eq

private def box30328_24_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram499_run0 0 0 0 7 (94769787918475) false).map Grid.toRows)
private def box30328_24_gram499_left : Option (Grid 12) := box30328_24_gram499_leftRows.map Grid.ofRows
private theorem box30328_24_gram499_left_eq : splitChild? row30328Orientation.signs box30328_24_gram499_run0 0 0 0 7 (94769787918475) false = box30328_24_gram499_left := by decide +kernel

private def box30328_24_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram499_run0 0 0 0 7 (94769787918475) true).map Grid.toRows)
private def box30328_24_gram499_right : Option (Grid 12) := box30328_24_gram499_rightRows.map Grid.ofRows
private theorem box30328_24_gram499_right_eq : splitChild? row30328Orientation.signs box30328_24_gram499_run0 0 0 0 7 (94769787918475) true = box30328_24_gram499_right := by decide +kernel

private def box30328_24_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram499_left.bind (run row30328Orientation.signs 1 0xa072))).map Grid.toRows)
private def box30328_24_gram500_run0 : Option (Grid 12) := box30328_24_gram500_run0Rows.map Grid.ofRows
private theorem box30328_24_gram500_run0_eq : (box30328_24_gram499_left.bind (run row30328Orientation.signs 1 0xa072)) = box30328_24_gram500_run0 := by decide +kernel

private theorem box30328_24_gram500_run : box30328_24_gram499_left.bind (run row30328Orientation.signs 1 0xa072) = box30328_24_gram500_run0 :=
  box30328_24_gram500_run0_eq

private def box30328_24_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram500_run0 0 0 5 7 (-106843893819365) false).map Grid.toRows)
private def box30328_24_gram500_left : Option (Grid 12) := box30328_24_gram500_leftRows.map Grid.ofRows
private theorem box30328_24_gram500_left_eq : splitChild? row30328Orientation.signs box30328_24_gram500_run0 0 0 5 7 (-106843893819365) false = box30328_24_gram500_left := by decide +kernel

private def box30328_24_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram500_run0 0 0 5 7 (-106843893819365) true).map Grid.toRows)
private def box30328_24_gram500_right : Option (Grid 12) := box30328_24_gram500_rightRows.map Grid.ofRows
private theorem box30328_24_gram500_right_eq : splitChild? row30328Orientation.signs box30328_24_gram500_run0 0 0 5 7 (-106843893819365) true = box30328_24_gram500_right := by decide +kernel

private def box30328_24_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram500_left.bind (run row30328Orientation.signs 32 0x80738752805282a072a0a8608730a8b7a0b782b68673807380a2b052a051a6b0637063b882b6b376a8758675b275a17587656572607271b072a063706372b052b071a0513270a12071207210a8b7a0b7b0a7b2a6a2b572b5b1a571a563a2b0526052a051a120a6b765b7a0b7b3a7b2a6a2b5ba75))).map Grid.toRows)
private def box30328_24_gram501_run0 : Option (Grid 12) := box30328_24_gram501_run0Rows.map Grid.ofRows
private theorem box30328_24_gram501_run0_eq : (box30328_24_gram500_left.bind (run row30328Orientation.signs 32 0x80738752805282a072a0a8608730a8b7a0b782b68673807380a2b052a051a6b0637063b882b6b376a8758675b275a17587656572607271b072a063706372b052b071a0513270a12071207210a8b7a0b7b0a7b2a6a2b572b5b1a571a563a2b0526052a051a120a6b765b7a0b7b3a7b2a6a2b5ba75)) = box30328_24_gram501_run0 := by decide +kernel

private def box30328_24_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram501_run0.bind (run row30328Orientation.signs 26 0x80738752805282a072a0a8608730a8b7a0b782b68673807380a2b052a051a6b0637063b882b6b376a8758675b275a17587656572))).map Grid.toRows)
private def box30328_24_gram501_run32 : Option (Grid 12) := box30328_24_gram501_run32Rows.map Grid.ofRows
private theorem box30328_24_gram501_run32_eq : (box30328_24_gram501_run0.bind (run row30328Orientation.signs 26 0x80738752805282a072a0a8608730a8b7a0b782b68673807380a2b052a051a6b0637063b882b6b376a8758675b275a17587656572)) = box30328_24_gram501_run32 := by decide +kernel

private theorem box30328_24_gram501_run : box30328_24_gram500_left.bind (run row30328Orientation.signs 58 0x80738752805282a072a0a8608730a8b7a0b782b68673807380a2b052a051a6b0637063b882b6b376a8758675b275a17587656572607271b072a063706372b052b071a0513270a12071207210a8b7a0b7b0a7b2a6a2b572b5b1a571a563a2b0526052a051a120a6b765b7a0b7b3a7b2a6a2b5ba75) = box30328_24_gram501_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x80738752805282a072a0a8608730a8b7a0b782b68673807380a2b052a051a6b0637063b882b6b376a8758675b275a17587656572607271b072a063706372b052b071a0513270a12071207210a8b7a0b7b0a7b2a6a2b572b5b1a571a563a2b0526052a051a120a6b765b7a0b7b3a7b2a6a2b5ba75 box30328_24_gram501_run0_eq (box30328_24_gram501_run32_eq)

def box30328_24_gram501 : Tree 12 := .close 58 0x80738752805282a072a0a8608730a8b7a0b782b68673807380a2b052a051a6b0637063b882b6b376a8758675b275a17587656572607271b072a063706372b052b071a0513270a12071207210a8b7a0b7b0a7b2a6a2b572b5b1a571a563a2b0526052a051a120a6b765b7a0b7b3a7b2a6a2b5ba75
private theorem box30328_24_gram501_checked : box30328_24_gram501.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram500_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram501_run (by decide +kernel)

private def box30328_24_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram500_right.bind (run row30328Orientation.signs 16 0x7150712050b675a672a6b0a6a076a6b576a571a5ba75a165b065615260526570))).map Grid.toRows)
private def box30328_24_gram502_run0 : Option (Grid 12) := box30328_24_gram502_run0Rows.map Grid.ofRows
private theorem box30328_24_gram502_run0_eq : (box30328_24_gram500_right.bind (run row30328Orientation.signs 16 0x7150712050b675a672a6b0a6a076a6b576a571a5ba75a165b065615260526570)) = box30328_24_gram502_run0 := by decide +kernel

private theorem box30328_24_gram502_run : box30328_24_gram500_right.bind (run row30328Orientation.signs 16 0x7150712050b675a672a6b0a6a076a6b576a571a5ba75a165b065615260526570) = box30328_24_gram502_run0 :=
  box30328_24_gram502_run0_eq

def box30328_24_gram502 : Tree 12 := .close 16 0x7150712050b675a672a6b0a6a076a6b576a571a5ba75a165b065615260526570
private theorem box30328_24_gram502_checked : box30328_24_gram502.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram500_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram502_run (by decide +kernel)

def box30328_24_gram500 : Tree 12 := .split 1 0xa072 5 7 (-106843893819365) box30328_24_gram501 box30328_24_gram502
private theorem box30328_24_gram500_checked : box30328_24_gram500.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram499_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram500_run box30328_24_gram500_left_eq box30328_24_gram500_right_eq box30328_24_gram501_checked box30328_24_gram502_checked

private def box30328_24_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram499_right.bind (run row30328Orientation.signs 4 0x8230a07380733270))).map Grid.toRows)
private def box30328_24_gram503_run0 : Option (Grid 12) := box30328_24_gram503_run0Rows.map Grid.ofRows
private theorem box30328_24_gram503_run0_eq : (box30328_24_gram499_right.bind (run row30328Orientation.signs 4 0x8230a07380733270)) = box30328_24_gram503_run0 := by decide +kernel

private theorem box30328_24_gram503_run : box30328_24_gram499_right.bind (run row30328Orientation.signs 4 0x8230a07380733270) = box30328_24_gram503_run0 :=
  box30328_24_gram503_run0_eq

private def box30328_24_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram503_run0 0 0 5 7 (-106843893819365) false).map Grid.toRows)
private def box30328_24_gram503_left : Option (Grid 12) := box30328_24_gram503_leftRows.map Grid.ofRows
private theorem box30328_24_gram503_left_eq : splitChild? row30328Orientation.signs box30328_24_gram503_run0 0 0 5 7 (-106843893819365) false = box30328_24_gram503_left := by decide +kernel

private def box30328_24_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram503_run0 0 0 5 7 (-106843893819365) true).map Grid.toRows)
private def box30328_24_gram503_right : Option (Grid 12) := box30328_24_gram503_rightRows.map Grid.ofRows
private theorem box30328_24_gram503_right_eq : splitChild? row30328Orientation.signs box30328_24_gram503_run0 0 0 5 7 (-106843893819365) true = box30328_24_gram503_right := by decide +kernel

private def box30328_24_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram503_left.bind (run row30328Orientation.signs 32 0x87638752873282a06370327072608730763063b8a8b782b6b3768675876560738052605282a063708730652063b8b3768673607363b8b376a052805282a06370807363a26372605272a03270a8b765b7b3a782b6b2a6a8b5a2b572b5a0b5ba7586758765))).map Grid.toRows)
private def box30328_24_gram504_run0 : Option (Grid 12) := box30328_24_gram504_run0Rows.map Grid.ofRows
private theorem box30328_24_gram504_run0_eq : (box30328_24_gram503_left.bind (run row30328Orientation.signs 32 0x87638752873282a06370327072608730763063b8a8b782b6b3768675876560738052605282a063708730652063b8b3768673607363b8b376a052805282a06370807363a26372605272a03270a8b765b7b3a782b6b2a6a8b5a2b572b5a0b5ba7586758765)) = box30328_24_gram504_run0 := by decide +kernel

private def box30328_24_gram504_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram504_run0.bind (run row30328Orientation.signs 18 0x87638752873282a06370327072608730763063b8a8b782b6b37686758765607380526052))).map Grid.toRows)
private def box30328_24_gram504_run32 : Option (Grid 12) := box30328_24_gram504_run32Rows.map Grid.ofRows
private theorem box30328_24_gram504_run32_eq : (box30328_24_gram504_run0.bind (run row30328Orientation.signs 18 0x87638752873282a06370327072608730763063b8a8b782b6b37686758765607380526052)) = box30328_24_gram504_run32 := by decide +kernel

private theorem box30328_24_gram504_run : box30328_24_gram503_left.bind (run row30328Orientation.signs 50 0x87638752873282a06370327072608730763063b8a8b782b6b3768675876560738052605282a063708730652063b8b3768673607363b8b376a052805282a06370807363a26372605272a03270a8b765b7b3a782b6b2a6a8b5a2b572b5a0b5ba7586758765) = box30328_24_gram504_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x87638752873282a06370327072608730763063b8a8b782b6b3768675876560738052605282a063708730652063b8b3768673607363b8b376a052805282a06370807363a26372605272a03270a8b765b7b3a782b6b2a6a8b5a2b572b5a0b5ba7586758765 box30328_24_gram504_run0_eq (box30328_24_gram504_run32_eq)

def box30328_24_gram504 : Tree 12 := .close 50 0x87638752873282a06370327072608730763063b8a8b782b6b3768675876560738052605282a063708730652063b8b3768673607363b8b376a052805282a06370807363a26372605272a03270a8b765b7b3a782b6b2a6a8b5a2b572b5a0b5ba7586758765
private theorem box30328_24_gram504_checked : box30328_24_gram504.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram503_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram504_run (by decide +kernel)

private def box30328_24_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram503_right.bind (run row30328Orientation.signs 13 0x7680873080b6867587658073b052605265b765a7b2a687b5ba75))).map Grid.toRows)
private def box30328_24_gram505_run0 : Option (Grid 12) := box30328_24_gram505_run0Rows.map Grid.ofRows
private theorem box30328_24_gram505_run0_eq : (box30328_24_gram503_right.bind (run row30328Orientation.signs 13 0x7680873080b6867587658073b052605265b765a7b2a687b5ba75)) = box30328_24_gram505_run0 := by decide +kernel

private theorem box30328_24_gram505_run : box30328_24_gram503_right.bind (run row30328Orientation.signs 13 0x7680873080b6867587658073b052605265b765a7b2a687b5ba75) = box30328_24_gram505_run0 :=
  box30328_24_gram505_run0_eq

def box30328_24_gram505 : Tree 12 := .close 13 0x7680873080b6867587658073b052605265b765a7b2a687b5ba75
private theorem box30328_24_gram505_checked : box30328_24_gram505.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram503_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram505_run (by decide +kernel)

def box30328_24_gram503 : Tree 12 := .split 4 0x8230a07380733270 5 7 (-106843893819365) box30328_24_gram504 box30328_24_gram505
private theorem box30328_24_gram503_checked : box30328_24_gram503.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram499_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram503_run box30328_24_gram503_left_eq box30328_24_gram503_right_eq box30328_24_gram504_checked box30328_24_gram505_checked

def box30328_24_gram499 : Tree 12 := .split 3 0xb05260522150 0 7 (94769787918475) box30328_24_gram500 box30328_24_gram503
private theorem box30328_24_gram499_checked : box30328_24_gram499.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram498_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram499_run box30328_24_gram499_left_eq box30328_24_gram499_right_eq box30328_24_gram500_checked box30328_24_gram503_checked

private theorem box30328_24_gram506_run : box30328_24_gram498_right.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram498_right :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram498_right

private def box30328_24_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram498_right 0 0 0 7 (94769787918475) false).map Grid.toRows)
private def box30328_24_gram506_left : Option (Grid 12) := box30328_24_gram506_leftRows.map Grid.ofRows
private theorem box30328_24_gram506_left_eq : splitChild? row30328Orientation.signs box30328_24_gram498_right 0 0 0 7 (94769787918475) false = box30328_24_gram506_left := by decide +kernel

private def box30328_24_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram498_right 0 0 0 7 (94769787918475) true).map Grid.toRows)
private def box30328_24_gram506_right : Option (Grid 12) := box30328_24_gram506_rightRows.map Grid.ofRows
private theorem box30328_24_gram506_right_eq : splitChild? row30328Orientation.signs box30328_24_gram498_right 0 0 0 7 (94769787918475) true = box30328_24_gram506_right := by decide +kernel

private theorem box30328_24_gram507_run : box30328_24_gram506_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram506_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram506_left

private def box30328_24_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram506_left 0 0 5 7 (-106843893819365) false).map Grid.toRows)
private def box30328_24_gram507_left : Option (Grid 12) := box30328_24_gram507_leftRows.map Grid.ofRows
private theorem box30328_24_gram507_left_eq : splitChild? row30328Orientation.signs box30328_24_gram506_left 0 0 5 7 (-106843893819365) false = box30328_24_gram507_left := by decide +kernel

private def box30328_24_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram506_left 0 0 5 7 (-106843893819365) true).map Grid.toRows)
private def box30328_24_gram507_right : Option (Grid 12) := box30328_24_gram507_rightRows.map Grid.ofRows
private theorem box30328_24_gram507_right_eq : splitChild? row30328Orientation.signs box30328_24_gram506_left 0 0 5 7 (-106843893819365) true = box30328_24_gram507_right := by decide +kernel

private def box30328_24_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram507_left.bind (run row30328Orientation.signs 6 0xa2b572b565b7b3a7b2a6ba75))).map Grid.toRows)
private def box30328_24_gram508_run0 : Option (Grid 12) := box30328_24_gram508_run0Rows.map Grid.ofRows
private theorem box30328_24_gram508_run0_eq : (box30328_24_gram507_left.bind (run row30328Orientation.signs 6 0xa2b572b565b7b3a7b2a6ba75)) = box30328_24_gram508_run0 := by decide +kernel

private theorem box30328_24_gram508_run : box30328_24_gram507_left.bind (run row30328Orientation.signs 6 0xa2b572b565b7b3a7b2a6ba75) = box30328_24_gram508_run0 :=
  box30328_24_gram508_run0_eq

private def box30328_24_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram508_run0 0 0 0 5 (197042227569503) false).map Grid.toRows)
private def box30328_24_gram508_left : Option (Grid 12) := box30328_24_gram508_leftRows.map Grid.ofRows
private theorem box30328_24_gram508_left_eq : splitChild? row30328Orientation.signs box30328_24_gram508_run0 0 0 0 5 (197042227569503) false = box30328_24_gram508_left := by decide +kernel

private def box30328_24_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram508_run0 0 0 0 5 (197042227569503) true).map Grid.toRows)
private def box30328_24_gram508_right : Option (Grid 12) := box30328_24_gram508_rightRows.map Grid.ofRows
private theorem box30328_24_gram508_right_eq : splitChild? row30328Orientation.signs box30328_24_gram508_run0 0 0 0 5 (197042227569503) true = box30328_24_gram508_right := by decide +kernel

private def box30328_24_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram508_left.bind (run row30328Orientation.signs 32 0x63b882b6b376867363b8b37663b8b3768673807363b8a8b78675876563706520b31063723172a0726072b052b251b051a051327071207210b1a571a5a1522150))).map Grid.toRows)
private def box30328_24_gram509_run0 : Option (Grid 12) := box30328_24_gram509_run0Rows.map Grid.ofRows
private theorem box30328_24_gram509_run0_eq : (box30328_24_gram508_left.bind (run row30328Orientation.signs 32 0x63b882b6b376867363b8b37663b8b3768673807363b8a8b78675876563706520b31063723172a0726072b052b251b051a051327071207210b1a571a5a1522150)) = box30328_24_gram509_run0 := by decide +kernel

private theorem box30328_24_gram509_run : box30328_24_gram508_left.bind (run row30328Orientation.signs 32 0x63b882b6b376867363b8b37663b8b3768673807363b8a8b78675876563706520b31063723172a0726072b052b251b051a051327071207210b1a571a5a1522150) = box30328_24_gram509_run0 :=
  box30328_24_gram509_run0_eq

private def box30328_24_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram509_run0 0 0 0 7 (83406183512805) false).map Grid.toRows)
private def box30328_24_gram509_left : Option (Grid 12) := box30328_24_gram509_leftRows.map Grid.ofRows
private theorem box30328_24_gram509_left_eq : splitChild? row30328Orientation.signs box30328_24_gram509_run0 0 0 0 7 (83406183512805) false = box30328_24_gram509_left := by decide +kernel

private def box30328_24_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram509_run0 0 0 0 7 (83406183512805) true).map Grid.toRows)
private def box30328_24_gram509_right : Option (Grid 12) := box30328_24_gram509_rightRows.map Grid.ofRows
private theorem box30328_24_gram509_right_eq : splitChild? row30328Orientation.signs box30328_24_gram509_run0 0 0 0 7 (83406183512805) true = box30328_24_gram509_right := by decide +kernel

private def box30328_24_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram509_left.bind (run row30328Orientation.signs 26 0x708676838673807360738752873282a06370873063b8a8b782b680b6b376867360728752b052b271b07182a06370327071207210))).map Grid.toRows)
private def box30328_24_gram510_run0 : Option (Grid 12) := box30328_24_gram510_run0Rows.map Grid.ofRows
private theorem box30328_24_gram510_run0_eq : (box30328_24_gram509_left.bind (run row30328Orientation.signs 26 0x708676838673807360738752873282a06370873063b8a8b782b680b6b376867360728752b052b271b07182a06370327071207210)) = box30328_24_gram510_run0 := by decide +kernel

private theorem box30328_24_gram510_run : box30328_24_gram509_left.bind (run row30328Orientation.signs 26 0x708676838673807360738752873282a06370873063b8a8b782b680b6b376867360728752b052b271b07182a06370327071207210) = box30328_24_gram510_run0 :=
  box30328_24_gram510_run0_eq

def box30328_24_gram510 : Tree 12 := .close 26 0x708676838673807360738752873282a06370873063b8a8b782b680b6b376867360728752b052b271b07182a06370327071207210
private theorem box30328_24_gram510_checked : box30328_24_gram510.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram509_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram510_run (by decide +kernel)

private def box30328_24_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram509_right.bind (run row30328Orientation.signs 29 0x83528532827032705360726087307620652063b882b680b6b3765376867587656073605287306520531063b8b376867380736073805282a06370))).map Grid.toRows)
private def box30328_24_gram511_run0 : Option (Grid 12) := box30328_24_gram511_run0Rows.map Grid.ofRows
private theorem box30328_24_gram511_run0_eq : (box30328_24_gram509_right.bind (run row30328Orientation.signs 29 0x83528532827032705360726087307620652063b882b680b6b3765376867587656073605287306520531063b8b376867380736073805282a06370)) = box30328_24_gram511_run0 := by decide +kernel

private theorem box30328_24_gram511_run : box30328_24_gram509_right.bind (run row30328Orientation.signs 29 0x83528532827032705360726087307620652063b882b680b6b3765376867587656073605287306520531063b8b376867380736073805282a06370) = box30328_24_gram511_run0 :=
  box30328_24_gram511_run0_eq

def box30328_24_gram511 : Tree 12 := .close 29 0x83528532827032705360726087307620652063b882b680b6b3765376867587656073605287306520531063b8b376867380736073805282a06370
private theorem box30328_24_gram511_checked : box30328_24_gram511.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram509_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram511_run (by decide +kernel)

def box30328_24_gram509 : Tree 12 := .split 32 0x63b882b6b376867363b8b37663b8b3768673807363b8a8b78675876563706520b31063723172a0726072b052b251b051a051327071207210b1a571a5a1522150 0 7 (83406183512805) box30328_24_gram510 box30328_24_gram511
private theorem box30328_24_gram509_checked : box30328_24_gram509.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram508_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram509_run box30328_24_gram509_left_eq box30328_24_gram509_right_eq box30328_24_gram510_checked box30328_24_gram511_checked

private def box30328_24_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram508_right.bind (run row30328Orientation.signs 12 0x6052652063726052a05132706520721071a5a15260522150))).map Grid.toRows)
private def box30328_24_gram512_run0 : Option (Grid 12) := box30328_24_gram512_run0Rows.map Grid.ofRows
private theorem box30328_24_gram512_run0_eq : (box30328_24_gram508_right.bind (run row30328Orientation.signs 12 0x6052652063726052a05132706520721071a5a15260522150)) = box30328_24_gram512_run0 := by decide +kernel

private theorem box30328_24_gram512_run : box30328_24_gram508_right.bind (run row30328Orientation.signs 12 0x6052652063726052a05132706520721071a5a15260522150) = box30328_24_gram512_run0 :=
  box30328_24_gram512_run0_eq

private def box30328_24_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram512_run0 0 0 0 7 (83406183512805) false).map Grid.toRows)
private def box30328_24_gram512_left : Option (Grid 12) := box30328_24_gram512_leftRows.map Grid.ofRows
private theorem box30328_24_gram512_left_eq : splitChild? row30328Orientation.signs box30328_24_gram512_run0 0 0 0 7 (83406183512805) false = box30328_24_gram512_left := by decide +kernel

private def box30328_24_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram512_run0 0 0 0 7 (83406183512805) true).map Grid.toRows)
private def box30328_24_gram512_right : Option (Grid 12) := box30328_24_gram512_rightRows.map Grid.ofRows
private theorem box30328_24_gram512_right_eq : splitChild? row30328Orientation.signs box30328_24_gram512_run0 0 0 0 7 (83406183512805) true = box30328_24_gram512_right := by decide +kernel

private def box30328_24_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram512_left.bind (run row30328Orientation.signs 32 0x876363708730762072858765607380a26052a8328730652063b8a3b782b6b37686738073607380a282a063b8a8b782b6b3768765867380736370652063b8b37686758765a07260726370327065207210))).map Grid.toRows)
private def box30328_24_gram513_run0 : Option (Grid 12) := box30328_24_gram513_run0Rows.map Grid.ofRows
private theorem box30328_24_gram513_run0_eq : (box30328_24_gram512_left.bind (run row30328Orientation.signs 32 0x876363708730762072858765607380a26052a8328730652063b8a3b782b6b37686738073607380a282a063b8a8b782b6b3768765867380736370652063b8b37686758765a07260726370327065207210)) = box30328_24_gram513_run0 := by decide +kernel

private def box30328_24_gram513_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram513_run0.bind (run row30328Orientation.signs 8 0x876363708730762072858765607380a2))).map Grid.toRows)
private def box30328_24_gram513_run32 : Option (Grid 12) := box30328_24_gram513_run32Rows.map Grid.ofRows
private theorem box30328_24_gram513_run32_eq : (box30328_24_gram513_run0.bind (run row30328Orientation.signs 8 0x876363708730762072858765607380a2)) = box30328_24_gram513_run32 := by decide +kernel

private theorem box30328_24_gram513_run : box30328_24_gram512_left.bind (run row30328Orientation.signs 40 0x876363708730762072858765607380a26052a8328730652063b8a3b782b6b37686738073607380a282a063b8a8b782b6b3768765867380736370652063b8b37686758765a07260726370327065207210) = box30328_24_gram513_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x876363708730762072858765607380a26052a8328730652063b8a3b782b6b37686738073607380a282a063b8a8b782b6b3768765867380736370652063b8b37686758765a07260726370327065207210 box30328_24_gram513_run0_eq (box30328_24_gram513_run32_eq)

def box30328_24_gram513 : Tree 12 := .close 40 0x876363708730762072858765607380a26052a8328730652063b8a3b782b6b37686738073607380a282a063b8a8b782b6b3768765867380736370652063b8b37686758765a07260726370327065207210
private theorem box30328_24_gram513_checked : box30328_24_gram513.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram512_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram513_run (by decide +kernel)

private def box30328_24_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram512_right.bind (run row30328Orientation.signs 24 0x87528732327072606073605282a0652063b8a8b782b6b376867380736073607272a063b8b37686758765a07363706520))).map Grid.toRows)
private def box30328_24_gram514_run0 : Option (Grid 12) := box30328_24_gram514_run0Rows.map Grid.ofRows
private theorem box30328_24_gram514_run0_eq : (box30328_24_gram512_right.bind (run row30328Orientation.signs 24 0x87528732327072606073605282a0652063b8a8b782b6b376867380736073607272a063b8b37686758765a07363706520)) = box30328_24_gram514_run0 := by decide +kernel

private theorem box30328_24_gram514_run : box30328_24_gram512_right.bind (run row30328Orientation.signs 24 0x87528732327072606073605282a0652063b8a8b782b6b376867380736073607272a063b8b37686758765a07363706520) = box30328_24_gram514_run0 :=
  box30328_24_gram514_run0_eq

def box30328_24_gram514 : Tree 12 := .close 24 0x87528732327072606073605282a0652063b8a8b782b6b376867380736073607272a063b8b37686758765a07363706520
private theorem box30328_24_gram514_checked : box30328_24_gram514.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram512_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram514_run (by decide +kernel)

def box30328_24_gram512 : Tree 12 := .split 12 0x6052652063726052a05132706520721071a5a15260522150 0 7 (83406183512805) box30328_24_gram513 box30328_24_gram514
private theorem box30328_24_gram512_checked : box30328_24_gram512.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram508_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram512_run box30328_24_gram512_left_eq box30328_24_gram512_right_eq box30328_24_gram513_checked box30328_24_gram514_checked

def box30328_24_gram508 : Tree 12 := .split 6 0xa2b572b565b7b3a7b2a6ba75 0 5 (197042227569503) box30328_24_gram509 box30328_24_gram512
private theorem box30328_24_gram508_checked : box30328_24_gram508.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram507_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram508_run box30328_24_gram508_left_eq box30328_24_gram508_right_eq box30328_24_gram509_checked box30328_24_gram512_checked

private def box30328_24_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram507_right.bind (run row30328Orientation.signs 32 0x807387637063805282a063708760763063b8a8b7b3a782b6b376a37680736370876063b7b3a780736372a370327080b6a076a6b5a2b572b586758765a072b052605265b765a7b2a6ba75))).map Grid.toRows)
private def box30328_24_gram515_run0 : Option (Grid 12) := box30328_24_gram515_run0Rows.map Grid.ofRows
private theorem box30328_24_gram515_run0_eq : (box30328_24_gram507_right.bind (run row30328Orientation.signs 32 0x807387637063805282a063708760763063b8a8b7b3a782b6b376a37680736370876063b7b3a780736372a370327080b6a076a6b5a2b572b586758765a072b052605265b765a7b2a6ba75)) = box30328_24_gram515_run0 := by decide +kernel

private def box30328_24_gram515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram515_run0.bind (run row30328Orientation.signs 5 0x807387637063805282a0))).map Grid.toRows)
private def box30328_24_gram515_run32 : Option (Grid 12) := box30328_24_gram515_run32Rows.map Grid.ofRows
private theorem box30328_24_gram515_run32_eq : (box30328_24_gram515_run0.bind (run row30328Orientation.signs 5 0x807387637063805282a0)) = box30328_24_gram515_run32 := by decide +kernel

private theorem box30328_24_gram515_run : box30328_24_gram507_right.bind (run row30328Orientation.signs 37 0x807387637063805282a063708760763063b8a8b7b3a782b6b376a37680736370876063b7b3a780736372a370327080b6a076a6b5a2b572b586758765a072b052605265b765a7b2a6ba75) = box30328_24_gram515_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x807387637063805282a063708760763063b8a8b7b3a782b6b376a37680736370876063b7b3a780736372a370327080b6a076a6b5a2b572b586758765a072b052605265b765a7b2a6ba75 box30328_24_gram515_run0_eq (box30328_24_gram515_run32_eq)

def box30328_24_gram515 : Tree 12 := .close 37 0x807387637063805282a063708760763063b8a8b7b3a782b6b376a37680736370876063b7b3a780736372a370327080b6a076a6b5a2b572b586758765a072b052605265b765a7b2a6ba75
private theorem box30328_24_gram515_checked : box30328_24_gram515.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram507_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram515_run (by decide +kernel)

def box30328_24_gram507 : Tree 12 := .split 0 0x0 5 7 (-106843893819365) box30328_24_gram508 box30328_24_gram515
private theorem box30328_24_gram507_checked : box30328_24_gram507.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram506_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram507_run box30328_24_gram507_left_eq box30328_24_gram507_right_eq box30328_24_gram508_checked box30328_24_gram515_checked

private def box30328_24_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram506_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_24_gram516_run0 : Option (Grid 12) := box30328_24_gram516_run0Rows.map Grid.ofRows
private theorem box30328_24_gram516_run0_eq : (box30328_24_gram506_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_24_gram516_run0 := by decide +kernel

private theorem box30328_24_gram516_run : box30328_24_gram506_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_24_gram516_run0 :=
  box30328_24_gram516_run0_eq

private def box30328_24_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram516_run0 0 0 5 7 (-106843893819365) false).map Grid.toRows)
private def box30328_24_gram516_left : Option (Grid 12) := box30328_24_gram516_leftRows.map Grid.ofRows
private theorem box30328_24_gram516_left_eq : splitChild? row30328Orientation.signs box30328_24_gram516_run0 0 0 5 7 (-106843893819365) false = box30328_24_gram516_left := by decide +kernel

private def box30328_24_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram516_run0 0 0 5 7 (-106843893819365) true).map Grid.toRows)
private def box30328_24_gram516_right : Option (Grid 12) := box30328_24_gram516_rightRows.map Grid.ofRows
private theorem box30328_24_gram516_right_eq : splitChild? row30328Orientation.signs box30328_24_gram516_run0 0 0 5 7 (-106843893819365) true = box30328_24_gram516_right := by decide +kernel

private def box30328_24_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram516_left.bind (run row30328Orientation.signs 32 0x807380a28730a8b782b680b686758765b265b06260526520607363b8b376867363b8b376b0a5807363a263706372a052605272a0327065b7b3a7a2b572b5a0b5ba7586758765))).map Grid.toRows)
private def box30328_24_gram517_run0 : Option (Grid 12) := box30328_24_gram517_run0Rows.map Grid.ofRows
private theorem box30328_24_gram517_run0_eq : (box30328_24_gram516_left.bind (run row30328Orientation.signs 32 0x807380a28730a8b782b680b686758765b265b06260526520607363b8b376867363b8b376b0a5807363a263706372a052605272a0327065b7b3a7a2b572b5a0b5ba7586758765)) = box30328_24_gram517_run0 := by decide +kernel

private def box30328_24_gram517_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram517_run0.bind (run row30328Orientation.signs 3 0x807380a28730))).map Grid.toRows)
private def box30328_24_gram517_run32 : Option (Grid 12) := box30328_24_gram517_run32Rows.map Grid.ofRows
private theorem box30328_24_gram517_run32_eq : (box30328_24_gram517_run0.bind (run row30328Orientation.signs 3 0x807380a28730)) = box30328_24_gram517_run32 := by decide +kernel

private theorem box30328_24_gram517_run : box30328_24_gram516_left.bind (run row30328Orientation.signs 35 0x807380a28730a8b782b680b686758765b265b06260526520607363b8b376867363b8b376b0a5807363a263706372a052605272a0327065b7b3a7a2b572b5a0b5ba7586758765) = box30328_24_gram517_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x807380a28730a8b782b680b686758765b265b06260526520607363b8b376867363b8b376b0a5807363a263706372a052605272a0327065b7b3a7a2b572b5a0b5ba7586758765 box30328_24_gram517_run0_eq (box30328_24_gram517_run32_eq)

def box30328_24_gram517 : Tree 12 := .close 35 0x807380a28730a8b782b680b686758765b265b06260526520607363b8b376867363b8b376b0a5807363a263706372a052605272a0327065b7b3a7a2b572b5a0b5ba7586758765
private theorem box30328_24_gram517_checked : box30328_24_gram517.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram516_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram517_run (by decide +kernel)

private def box30328_24_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram516_right.bind (run row30328Orientation.signs 32 0x632060b832a8a8b7a3b7b3a7b0a782b6b376a37670838073805286a082a06370a8608760a8b782b680b6a076a6b58675876580736372b052a0526052327065b765a7b2a687b5a2b572b5ba75))).map Grid.toRows)
private def box30328_24_gram518_run0 : Option (Grid 12) := box30328_24_gram518_run0Rows.map Grid.ofRows
private theorem box30328_24_gram518_run0_eq : (box30328_24_gram516_right.bind (run row30328Orientation.signs 32 0x632060b832a8a8b7a3b7b3a7b0a782b6b376a37670838073805286a082a06370a8608760a8b782b680b6a076a6b58675876580736372b052a0526052327065b765a7b2a687b5a2b572b5ba75)) = box30328_24_gram518_run0 := by decide +kernel

private def box30328_24_gram518_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram518_run0.bind (run row30328Orientation.signs 6 0x632060b832a8a8b7a3b7b3a7))).map Grid.toRows)
private def box30328_24_gram518_run32 : Option (Grid 12) := box30328_24_gram518_run32Rows.map Grid.ofRows
private theorem box30328_24_gram518_run32_eq : (box30328_24_gram518_run0.bind (run row30328Orientation.signs 6 0x632060b832a8a8b7a3b7b3a7)) = box30328_24_gram518_run32 := by decide +kernel

private theorem box30328_24_gram518_run : box30328_24_gram516_right.bind (run row30328Orientation.signs 38 0x632060b832a8a8b7a3b7b3a7b0a782b6b376a37670838073805286a082a06370a8608760a8b782b680b6a076a6b58675876580736372b052a0526052327065b765a7b2a687b5a2b572b5ba75) = box30328_24_gram518_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x632060b832a8a8b7a3b7b3a7b0a782b6b376a37670838073805286a082a06370a8608760a8b782b680b6a076a6b58675876580736372b052a0526052327065b765a7b2a687b5a2b572b5ba75 box30328_24_gram518_run0_eq (box30328_24_gram518_run32_eq)

def box30328_24_gram518 : Tree 12 := .close 38 0x632060b832a8a8b7a3b7b3a7b0a782b6b376a37670838073805286a082a06370a8608760a8b782b680b6a076a6b58675876580736372b052a0526052327065b765a7b2a687b5a2b572b5ba75
private theorem box30328_24_gram518_checked : box30328_24_gram518.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram516_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram518_run (by decide +kernel)

def box30328_24_gram516 : Tree 12 := .split 1 0xa073 5 7 (-106843893819365) box30328_24_gram517 box30328_24_gram518
private theorem box30328_24_gram516_checked : box30328_24_gram516.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram506_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram516_run box30328_24_gram516_left_eq box30328_24_gram516_right_eq box30328_24_gram517_checked box30328_24_gram518_checked

def box30328_24_gram506 : Tree 12 := .split 0 0x0 0 7 (94769787918475) box30328_24_gram507 box30328_24_gram516
private theorem box30328_24_gram506_checked : box30328_24_gram506.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram498_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram506_run box30328_24_gram506_left_eq box30328_24_gram506_right_eq box30328_24_gram507_checked box30328_24_gram516_checked

def box30328_24_gram498 : Tree 12 := .split 9 0xb2a672a672b58765a6b765b7b2a6a6b5ba75 0 5 (185678623163833) box30328_24_gram499 box30328_24_gram506
private theorem box30328_24_gram498_checked : box30328_24_gram498.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram497_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram498_run box30328_24_gram498_left_eq box30328_24_gram498_right_eq box30328_24_gram499_checked box30328_24_gram506_checked

private def box30328_24_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram497_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_24_gram519_run0 : Option (Grid 12) := box30328_24_gram519_run0Rows.map Grid.ofRows
private theorem box30328_24_gram519_run0_eq : (box30328_24_gram497_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_24_gram519_run0 := by decide +kernel

private theorem box30328_24_gram519_run : box30328_24_gram497_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_24_gram519_run0 :=
  box30328_24_gram519_run0_eq

def box30328_24_gram519 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_24_gram519_checked : box30328_24_gram519.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram497_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram519_run (by decide +kernel)

def box30328_24_gram497 : Tree 12 := .split 1 0xa073 5 7 (-87830858226638) box30328_24_gram498 box30328_24_gram519
private theorem box30328_24_gram497_checked : box30328_24_gram497.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram485_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram497_run box30328_24_gram497_left_eq box30328_24_gram497_right_eq box30328_24_gram498_checked box30328_24_gram519_checked

def box30328_24_gram485 : Tree 12 := .split 1 0x6052 0 7 (72042579107136) box30328_24_gram486 box30328_24_gram497
theorem box30328_24_gram485_checked : box30328_24_gram485.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram473_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram485_run box30328_24_gram485_left_eq box30328_24_gram485_right_eq box30328_24_gram486_checked box30328_24_gram497_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
