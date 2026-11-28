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
private def box30328_31_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram474_right.bind (run row30328Orientation.signs 16 0xa0b772b5b052b2a6a67272b5b2a6a67272a0a0b772b5b052b2a6a672a0b5ba75))).map Grid.toRows)
private def box30328_31_gram492_run0 : Option (Grid 12) := box30328_31_gram492_run0Rows.map Grid.ofRows
private theorem box30328_31_gram492_run0_eq : (box30328_31_gram474_right.bind (run row30328Orientation.signs 16 0xa0b772b5b052b2a6a67272b5b2a6a67272a0a0b772b5b052b2a6a672a0b5ba75)) = box30328_31_gram492_run0 := by decide +kernel

private theorem box30328_31_gram492_run : box30328_31_gram474_right.bind (run row30328Orientation.signs 16 0xa0b772b5b052b2a6a67272b5b2a6a67272a0a0b772b5b052b2a6a672a0b5ba75) = box30328_31_gram492_run0 :=
  box30328_31_gram492_run0_eq

private def box30328_31_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram492_run0 0 0 0 5 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram492_left : Option (Grid 12) := box30328_31_gram492_leftRows.map Grid.ofRows
private theorem box30328_31_gram492_left_eq : splitChild? row30328Orientation.signs box30328_31_gram492_run0 0 0 0 5 (131267027983804) false = box30328_31_gram492_left := by decide +kernel

private def box30328_31_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram492_run0 0 0 0 5 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram492_right : Option (Grid 12) := box30328_31_gram492_rightRows.map Grid.ofRows
private theorem box30328_31_gram492_right_eq : splitChild? row30328Orientation.signs box30328_31_gram492_run0 0 0 0 5 (131267027983804) true = box30328_31_gram492_right := by decide +kernel

private def box30328_31_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram492_left.bind (run row30328Orientation.signs 32 0x7065657360737563765363726072763265325320321063b853b731b7b3a58653a372637232a05320321063b853a7a2b5b1a58675b275a1756572a3723172a051b3a032a071207210a0b7a2b572b571a5b275a175a372b052a0513270a1207120b2107210a0b7b3a7b0a772b571a5b052a051a120a0b7b2a6a672b05272a02150))).map Grid.toRows)
private def box30328_31_gram493_run0 : Option (Grid 12) := box30328_31_gram493_run0Rows.map Grid.ofRows
private theorem box30328_31_gram493_run0_eq : (box30328_31_gram492_left.bind (run row30328Orientation.signs 32 0x7065657360737563765363726072763265325320321063b853b731b7b3a58653a372637232a05320321063b853a7a2b5b1a58675b275a1756572a3723172a051b3a032a071207210a0b7a2b572b571a5b275a175a372b052a0513270a1207120b2107210a0b7b3a7b0a772b571a5b052a051a120a0b7b2a6a672b05272a02150)) = box30328_31_gram493_run0 := by decide +kernel

private def box30328_31_gram493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram493_run0.bind (run row30328Orientation.signs 32 0x7065657360737563765363726072763265325320321063b853b731b7b3a58653a372637232a05320321063b853a7a2b5b1a58675b275a1756572a3723172a051))).map Grid.toRows)
private def box30328_31_gram493_run32 : Option (Grid 12) := box30328_31_gram493_run32Rows.map Grid.ofRows
private theorem box30328_31_gram493_run32_eq : (box30328_31_gram493_run0.bind (run row30328Orientation.signs 32 0x7065657360737563765363726072763265325320321063b853b731b7b3a58653a372637232a05320321063b853a7a2b5b1a58675b275a1756572a3723172a051)) = box30328_31_gram493_run32 := by decide +kernel

private theorem box30328_31_gram493_run : box30328_31_gram492_left.bind (run row30328Orientation.signs 64 0x7065657360737563765363726072763265325320321063b853b731b7b3a58653a372637232a05320321063b853a7a2b5b1a58675b275a1756572a3723172a051b3a032a071207210a0b7a2b572b571a5b275a175a372b052a0513270a1207120b2107210a0b7b3a7b0a772b571a5b052a051a120a0b7b2a6a672b05272a02150) = box30328_31_gram493_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x7065657360737563765363726072763265325320321063b853b731b7b3a58653a372637232a05320321063b853a7a2b5b1a58675b275a1756572a3723172a051b3a032a071207210a0b7a2b572b571a5b275a175a372b052a0513270a1207120b2107210a0b7b3a7b0a772b571a5b052a051a120a0b7b2a6a672b05272a02150 box30328_31_gram493_run0_eq (box30328_31_gram493_run32_eq)

def box30328_31_gram493 : Tree 12 := .close 64 0x7065657360737563765363726072763265325320321063b853b731b7b3a58653a372637232a05320321063b853a7a2b5b1a58675b275a1756572a3723172a051b3a032a071207210a0b7a2b572b571a5b275a175a372b052a0513270a1207120b2107210a0b7b3a7b0a772b571a5b052a051a120a0b7b2a6a672b05272a02150
private theorem box30328_31_gram493_checked : box30328_31_gram493.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram492_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram493_run (by decide +kernel)

private def box30328_31_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram492_right.bind (run row30328Orientation.signs 5 0x71a5a120a0b7b0522150))).map Grid.toRows)
private def box30328_31_gram494_run0 : Option (Grid 12) := box30328_31_gram494_run0Rows.map Grid.ofRows
private theorem box30328_31_gram494_run0_eq : (box30328_31_gram492_right.bind (run row30328Orientation.signs 5 0x71a5a120a0b7b0522150)) = box30328_31_gram494_run0 := by decide +kernel

private theorem box30328_31_gram494_run : box30328_31_gram492_right.bind (run row30328Orientation.signs 5 0x71a5a120a0b7b0522150) = box30328_31_gram494_run0 :=
  box30328_31_gram494_run0_eq

private def box30328_31_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram494_run0 0 0 0 7 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram494_left : Option (Grid 12) := box30328_31_gram494_leftRows.map Grid.ofRows
private theorem box30328_31_gram494_left_eq : splitChild? row30328Orientation.signs box30328_31_gram494_run0 0 0 0 7 (108857933793623) false = box30328_31_gram494_left := by decide +kernel

private def box30328_31_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram494_run0 0 0 0 7 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram494_right : Option (Grid 12) := box30328_31_gram494_rightRows.map Grid.ofRows
private theorem box30328_31_gram494_right_eq : splitChild? row30328Orientation.signs box30328_31_gram494_run0 0 0 0 7 (108857933793623) true = box30328_31_gram494_right := by decide +kernel

private def box30328_31_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram494_left.bind (run row30328Orientation.signs 13 0x7150712050b7b0a772b571a5b075a172b052b271a05171207210))).map Grid.toRows)
private def box30328_31_gram495_run0 : Option (Grid 12) := box30328_31_gram495_run0Rows.map Grid.ofRows
private theorem box30328_31_gram495_run0_eq : (box30328_31_gram494_left.bind (run row30328Orientation.signs 13 0x7150712050b7b0a772b571a5b075a172b052b271a05171207210)) = box30328_31_gram495_run0 := by decide +kernel

private theorem box30328_31_gram495_run : box30328_31_gram494_left.bind (run row30328Orientation.signs 13 0x7150712050b7b0a772b571a5b075a172b052b271a05171207210) = box30328_31_gram495_run0 :=
  box30328_31_gram495_run0_eq

def box30328_31_gram495 : Tree 12 := .close 13 0x7150712050b7b0a772b571a5b075a172b052b271a05171207210
private theorem box30328_31_gram495_checked : box30328_31_gram495.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram494_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram495_run (by decide +kernel)

private def box30328_31_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram494_right.bind (run row30328Orientation.signs 32 0x76535362653263b865838653637286ba63b853b7a853b31053103210a8b753b786758765b3a031706572a372317271b072a032a0a0b7b0a7a2b5b275a372b052a05132a0b2107210a0b7a2b5b1a571a5a175a372b0523270b2107210a1b7b0a7b1a571a5a051a1b771203120b3a77230))).map Grid.toRows)
private def box30328_31_gram496_run0 : Option (Grid 12) := box30328_31_gram496_run0Rows.map Grid.ofRows
private theorem box30328_31_gram496_run0_eq : (box30328_31_gram494_right.bind (run row30328Orientation.signs 32 0x76535362653263b865838653637286ba63b853b7a853b31053103210a8b753b786758765b3a031706572a372317271b072a032a0a0b7b0a7a2b5b275a372b052a05132a0b2107210a0b7a2b5b1a571a5a175a372b0523270b2107210a1b7b0a7b1a571a5a051a1b771203120b3a77230)) = box30328_31_gram496_run0 := by decide +kernel

private def box30328_31_gram496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram496_run0.bind (run row30328Orientation.signs 24 0x76535362653263b865838653637286ba63b853b7a853b31053103210a8b753b786758765b3a031706572a372317271b0))).map Grid.toRows)
private def box30328_31_gram496_run32 : Option (Grid 12) := box30328_31_gram496_run32Rows.map Grid.ofRows
private theorem box30328_31_gram496_run32_eq : (box30328_31_gram496_run0.bind (run row30328Orientation.signs 24 0x76535362653263b865838653637286ba63b853b7a853b31053103210a8b753b786758765b3a031706572a372317271b0)) = box30328_31_gram496_run32 := by decide +kernel

private theorem box30328_31_gram496_run : box30328_31_gram494_right.bind (run row30328Orientation.signs 56 0x76535362653263b865838653637286ba63b853b7a853b31053103210a8b753b786758765b3a031706572a372317271b072a032a0a0b7b0a7a2b5b275a372b052a05132a0b2107210a0b7a2b5b1a571a5a175a372b0523270b2107210a1b7b0a7b1a571a5a051a1b771203120b3a77230) = box30328_31_gram496_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x76535362653263b865838653637286ba63b853b7a853b31053103210a8b753b786758765b3a031706572a372317271b072a032a0a0b7b0a7a2b5b275a372b052a05132a0b2107210a0b7a2b5b1a571a5a175a372b0523270b2107210a1b7b0a7b1a571a5a051a1b771203120b3a77230 box30328_31_gram496_run0_eq (box30328_31_gram496_run32_eq)

def box30328_31_gram496 : Tree 12 := .close 56 0x76535362653263b865838653637286ba63b853b7a853b31053103210a8b753b786758765b3a031706572a372317271b072a032a0a0b7b0a7a2b5b275a372b052a05132a0b2107210a0b7a2b5b1a571a5a175a372b0523270b2107210a1b7b0a7b1a571a5a051a1b771203120b3a77230
private theorem box30328_31_gram496_checked : box30328_31_gram496.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram494_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram496_run (by decide +kernel)

def box30328_31_gram494 : Tree 12 := .split 5 0x71a5a120a0b7b0522150 0 7 (108857933793623) box30328_31_gram495 box30328_31_gram496
private theorem box30328_31_gram494_checked : box30328_31_gram494.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram492_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram494_run box30328_31_gram494_left_eq box30328_31_gram494_right_eq box30328_31_gram495_checked box30328_31_gram496_checked

def box30328_31_gram492 : Tree 12 := .split 16 0xa0b772b5b052b2a6a67272b5b2a6a67272a0a0b772b5b052b2a6a672a0b5ba75 0 5 (131267027983804) box30328_31_gram493 box30328_31_gram494
theorem box30328_31_gram492_checked : box30328_31_gram492.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram474_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram492_run box30328_31_gram492_left_eq box30328_31_gram492_right_eq box30328_31_gram493_checked box30328_31_gram494_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
