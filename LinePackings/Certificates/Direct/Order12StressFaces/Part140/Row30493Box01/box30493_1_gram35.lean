module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.Bounds

/-! # Gram checks for row 30493 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram34_left.bind (run row30493Orientation.signs 10 0x7032327070323270703232708720958398327032))).map Grid.toRows)
private def box30493_1_gram35_run0 : Option (Grid 12) := box30493_1_gram35_run0Rows.map Grid.ofRows
private theorem box30493_1_gram35_run0_eq : (box30493_1_gram34_left.bind (run row30493Orientation.signs 10 0x7032327070323270703232708720958398327032)) = box30493_1_gram35_run0 := by decide +kernel

private theorem box30493_1_gram35_run : box30493_1_gram34_left.bind (run row30493Orientation.signs 10 0x7032327070323270703232708720958398327032) = box30493_1_gram35_run0 :=
  box30493_1_gram35_run0_eq

private def box30493_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram35_run0 0 0 3 5 (-85872992000668) false).map Grid.toRows)
private def box30493_1_gram35_left : Option (Grid 12) := box30493_1_gram35_leftRows.map Grid.ofRows
private theorem box30493_1_gram35_left_eq : splitChild? row30493Orientation.signs box30493_1_gram35_run0 0 0 3 5 (-85872992000668) false = box30493_1_gram35_left := by decide +kernel

private def box30493_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram35_run0 0 0 3 5 (-85872992000668) true).map Grid.toRows)
private def box30493_1_gram35_right : Option (Grid 12) := box30493_1_gram35_rightRows.map Grid.ofRows
private theorem box30493_1_gram35_right_eq : splitChild? row30493Orientation.signs box30493_1_gram35_run0 0 0 3 5 (-85872992000668) true = box30493_1_gram35_right := by decide +kernel

private def box30493_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram35_left.bind (run row30493Orientation.signs 26 0x4031327071607120312076b5b3758732763275327032327021508253635260529832703250323270703232707032327070323270))).map Grid.toRows)
private def box30493_1_gram36_run0 : Option (Grid 12) := box30493_1_gram36_run0Rows.map Grid.ofRows
private theorem box30493_1_gram36_run0_eq : (box30493_1_gram35_left.bind (run row30493Orientation.signs 26 0x4031327071607120312076b5b3758732763275327032327021508253635260529832703250323270703232707032327070323270)) = box30493_1_gram36_run0 := by decide +kernel

private theorem box30493_1_gram36_run : box30493_1_gram35_left.bind (run row30493Orientation.signs 26 0x4031327071607120312076b5b3758732763275327032327021508253635260529832703250323270703232707032327070323270) = box30493_1_gram36_run0 :=
  box30493_1_gram36_run0_eq

private def box30493_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram36_run0 0 0 3 5 (-97738368295839) false).map Grid.toRows)
private def box30493_1_gram36_left : Option (Grid 12) := box30493_1_gram36_leftRows.map Grid.ofRows
private theorem box30493_1_gram36_left_eq : splitChild? row30493Orientation.signs box30493_1_gram36_run0 0 0 3 5 (-97738368295839) false = box30493_1_gram36_left := by decide +kernel

private def box30493_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram36_run0 0 0 3 5 (-97738368295839) true).map Grid.toRows)
private def box30493_1_gram36_right : Option (Grid 12) := box30493_1_gram36_rightRows.map Grid.ofRows
private theorem box30493_1_gram36_right_eq : splitChild? row30493Orientation.signs box30493_1_gram36_run0 0 0 3 5 (-97738368295839) true = box30493_1_gram36_right := by decide +kernel

private def box30493_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram36_left.bind (run row30493Orientation.signs 32 0x815454a384a243a28492a3924392a982a3829832a5815481a2818451a941a2314231318081608650312081baa3b89286a1859185b17591756175a194a5b3a2b3a2838073849298328732763243914231b860b5608160716086507650215071204210a3b8b8969286b975b375917561753175b07580739563b263b853875386538253215363526052953275325032))).map Grid.toRows)
private def box30493_1_gram37_run0 : Option (Grid 12) := box30493_1_gram37_run0Rows.map Grid.ofRows
private theorem box30493_1_gram37_run0_eq : (box30493_1_gram36_left.bind (run row30493Orientation.signs 32 0x815454a384a243a28492a3924392a982a3829832a5815481a2818451a941a2314231318081608650312081baa3b89286a1859185b17591756175a194a5b3a2b3a2838073849298328732763243914231b860b5608160716086507650215071204210a3b8b8969286b975b375917561753175b07580739563b263b853875386538253215363526052953275325032)) = box30493_1_gram37_run0 := by decide +kernel

private def box30493_1_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram37_run0.bind (run row30493Orientation.signs 32 0x815454a384a243a28492a3924392a982a3829832a5815481a2818451a941a2314231318081608650312081baa3b89286a1859185b17591756175a194a5b3a2b3a283807384929832873276324391))).map Grid.toRows)
private def box30493_1_gram37_run32 : Option (Grid 12) := box30493_1_gram37_run32Rows.map Grid.ofRows
private theorem box30493_1_gram37_run32_eq : (box30493_1_gram37_run0.bind (run row30493Orientation.signs 32 0x815454a384a243a28492a3924392a982a3829832a5815481a2818451a941a2314231318081608650312081baa3b89286a1859185b17591756175a194a5b3a2b3a283807384929832873276324391)) = box30493_1_gram37_run32 := by decide +kernel

private def box30493_1_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram37_run32.bind (run row30493Orientation.signs 7 0x815454a384a243a28492a3924392))).map Grid.toRows)
private def box30493_1_gram37_run64 : Option (Grid 12) := box30493_1_gram37_run64Rows.map Grid.ofRows
private theorem box30493_1_gram37_run64_eq : (box30493_1_gram37_run32.bind (run row30493Orientation.signs 7 0x815454a384a243a28492a3924392)) = box30493_1_gram37_run64 := by decide +kernel

private theorem box30493_1_gram37_run : box30493_1_gram36_left.bind (run row30493Orientation.signs 71 0x815454a384a243a28492a3924392a982a3829832a5815481a2818451a941a2314231318081608650312081baa3b89286a1859185b17591756175a194a5b3a2b3a2838073849298328732763243914231b860b5608160716086507650215071204210a3b8b8969286b975b375917561753175b07580739563b263b853875386538253215363526052953275325032) = box30493_1_gram37_run64 :=
  run_from_eq row30493Orientation.signs 32 39 0x815454a384a243a28492a3924392a982a3829832a5815481a2818451a941a2314231318081608650312081baa3b89286a1859185b17591756175a194a5b3a2b3a2838073849298328732763243914231b860b5608160716086507650215071204210a3b8b8969286b975b375917561753175b07580739563b263b853875386538253215363526052953275325032 box30493_1_gram37_run0_eq (run_from_eq row30493Orientation.signs 32 7 0x815454a384a243a28492a3924392a982a3829832a5815481a2818451a941a2314231318081608650312081baa3b89286a1859185b17591756175a194a5b3a2b3a283807384929832873276324391 box30493_1_gram37_run32_eq (box30493_1_gram37_run64_eq))

def box30493_1_gram37 : Tree 12 := .close 71 0x815454a384a243a28492a3924392a982a3829832a5815481a2818451a941a2314231318081608650312081baa3b89286a1859185b17591756175a194a5b3a2b3a2838073849298328732763243914231b860b5608160716086507650215071204210a3b8b8969286b975b375917561753175b07580739563b263b853875386538253215363526052953275325032
private theorem box30493_1_gram37_checked : box30493_1_gram37.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram36_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram37_run (by decide +kernel)

private def box30493_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram36_right.bind (run row30493Orientation.signs 22 0x81bab1a8a185b175a194a5b38160a3b8b896b975b3759175617580739563b853875386536352605275325032))).map Grid.toRows)
private def box30493_1_gram38_run0 : Option (Grid 12) := box30493_1_gram38_run0Rows.map Grid.ofRows
private theorem box30493_1_gram38_run0_eq : (box30493_1_gram36_right.bind (run row30493Orientation.signs 22 0x81bab1a8a185b175a194a5b38160a3b8b896b975b3759175617580739563b853875386536352605275325032)) = box30493_1_gram38_run0 := by decide +kernel

private theorem box30493_1_gram38_run : box30493_1_gram36_right.bind (run row30493Orientation.signs 22 0x81bab1a8a185b175a194a5b38160a3b8b896b975b3759175617580739563b853875386536352605275325032) = box30493_1_gram38_run0 :=
  box30493_1_gram38_run0_eq

def box30493_1_gram38 : Tree 12 := .close 22 0x81bab1a8a185b175a194a5b38160a3b8b896b975b3759175617580739563b853875386536352605275325032
private theorem box30493_1_gram38_checked : box30493_1_gram38.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram36_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram38_run (by decide +kernel)

def box30493_1_gram36 : Tree 12 := .split 26 0x4031327071607120312076b5b3758732763275327032327021508253635260529832703250323270703232707032327070323270 3 5 (-97738368295839) box30493_1_gram37 box30493_1_gram38
private theorem box30493_1_gram36_checked : box30493_1_gram36.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram35_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram36_run box30493_1_gram36_left_eq box30493_1_gram36_right_eq box30493_1_gram37_checked box30493_1_gram38_checked

private def box30493_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram35_right.bind (run row30493Orientation.signs 32 0xa194a1b3a982a3829832b160312092b6b375b1759175a2b3b063b95397538253635260529532753250323270716021602150a3b8a2b792b6b27676b5b975b3756175a7b3b83276327532703250323270b860b5607160b375b07576838073b263b063b953875386538253b36263526052873295327532703250323270))).map Grid.toRows)
private def box30493_1_gram39_run0 : Option (Grid 12) := box30493_1_gram39_run0Rows.map Grid.ofRows
private theorem box30493_1_gram39_run0_eq : (box30493_1_gram35_right.bind (run row30493Orientation.signs 32 0xa194a1b3a982a3829832b160312092b6b375b1759175a2b3b063b95397538253635260529532753250323270716021602150a3b8a2b792b6b27676b5b975b3756175a7b3b83276327532703250323270b860b5607160b375b07576838073b263b063b953875386538253b36263526052873295327532703250323270)) = box30493_1_gram39_run0 := by decide +kernel

private def box30493_1_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram39_run0.bind (run row30493Orientation.signs 30 0xa194a1b3a982a3829832b160312092b6b375b1759175a2b3b063b95397538253635260529532753250323270716021602150a3b8a2b792b6b27676b5))).map Grid.toRows)
private def box30493_1_gram39_run32 : Option (Grid 12) := box30493_1_gram39_run32Rows.map Grid.ofRows
private theorem box30493_1_gram39_run32_eq : (box30493_1_gram39_run0.bind (run row30493Orientation.signs 30 0xa194a1b3a982a3829832b160312092b6b375b1759175a2b3b063b95397538253635260529532753250323270716021602150a3b8a2b792b6b27676b5)) = box30493_1_gram39_run32 := by decide +kernel

private theorem box30493_1_gram39_run : box30493_1_gram35_right.bind (run row30493Orientation.signs 62 0xa194a1b3a982a3829832b160312092b6b375b1759175a2b3b063b95397538253635260529532753250323270716021602150a3b8a2b792b6b27676b5b975b3756175a7b3b83276327532703250323270b860b5607160b375b07576838073b263b063b953875386538253b36263526052873295327532703250323270) = box30493_1_gram39_run32 :=
  run_from_eq row30493Orientation.signs 32 30 0xa194a1b3a982a3829832b160312092b6b375b1759175a2b3b063b95397538253635260529532753250323270716021602150a3b8a2b792b6b27676b5b975b3756175a7b3b83276327532703250323270b860b5607160b375b07576838073b263b063b953875386538253b36263526052873295327532703250323270 box30493_1_gram39_run0_eq (box30493_1_gram39_run32_eq)

def box30493_1_gram39 : Tree 12 := .close 62 0xa194a1b3a982a3829832b160312092b6b375b1759175a2b3b063b95397538253635260529532753250323270716021602150a3b8a2b792b6b27676b5b975b3756175a7b3b83276327532703250323270b860b5607160b375b07576838073b263b063b953875386538253b36263526052873295327532703250323270
private theorem box30493_1_gram39_checked : box30493_1_gram39.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram35_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram39_run (by decide +kernel)

def box30493_1_gram35 : Tree 12 := .split 10 0x7032327070323270703232708720958398327032 3 5 (-85872992000668) box30493_1_gram36 box30493_1_gram39
theorem box30493_1_gram35_checked : box30493_1_gram35.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram34_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram35_run box30493_1_gram35_left_eq box30493_1_gram35_right_eq box30493_1_gram36_checked box30493_1_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
