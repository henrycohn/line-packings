module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.Bounds

/-! # Gram checks for row 30493 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram27_left.bind (run row30493Orientation.signs 6 0x703232707032327087207032))).map Grid.toRows)
private def box30493_5_gram28_run0 : Option (Grid 12) := box30493_5_gram28_run0Rows.map Grid.ofRows
private theorem box30493_5_gram28_run0_eq : (box30493_5_gram27_left.bind (run row30493Orientation.signs 6 0x703232707032327087207032)) = box30493_5_gram28_run0 := by decide +kernel

private theorem box30493_5_gram28_run : box30493_5_gram27_left.bind (run row30493Orientation.signs 6 0x703232707032327087207032) = box30493_5_gram28_run0 :=
  box30493_5_gram28_run0_eq

private def box30493_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram28_run0 0 0 3 5 (-65738790323292) false).map Grid.toRows)
private def box30493_5_gram28_left : Option (Grid 12) := box30493_5_gram28_leftRows.map Grid.ofRows
private theorem box30493_5_gram28_left_eq : splitChild? row30493Orientation.signs box30493_5_gram28_run0 0 0 3 5 (-65738790323292) false = box30493_5_gram28_left := by decide +kernel

private def box30493_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram28_run0 0 0 3 5 (-65738790323292) true).map Grid.toRows)
private def box30493_5_gram28_right : Option (Grid 12) := box30493_5_gram28_rightRows.map Grid.ofRows
private theorem box30493_5_gram28_right_eq : splitChild? row30493Orientation.signs box30493_5_gram28_run0 0 0 3 5 (-65738790323292) true = box30493_5_gram28_right := by decide +kernel

private def box30493_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram28_left.bind (run row30493Orientation.signs 15 0x3270957676b5763275327032327070323270956363527032327070323270))).map Grid.toRows)
private def box30493_5_gram29_run0 : Option (Grid 12) := box30493_5_gram29_run0Rows.map Grid.ofRows
private theorem box30493_5_gram29_run0_eq : (box30493_5_gram28_left.bind (run row30493Orientation.signs 15 0x3270957676b5763275327032327070323270956363527032327070323270)) = box30493_5_gram29_run0 := by decide +kernel

private theorem box30493_5_gram29_run : box30493_5_gram28_left.bind (run row30493Orientation.signs 15 0x3270957676b5763275327032327070323270956363527032327070323270) = box30493_5_gram29_run0 :=
  box30493_5_gram29_run0_eq

private def box30493_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram29_run0 0 0 3 5 (-89116408366095) false).map Grid.toRows)
private def box30493_5_gram29_left : Option (Grid 12) := box30493_5_gram29_leftRows.map Grid.ofRows
private theorem box30493_5_gram29_left_eq : splitChild? row30493Orientation.signs box30493_5_gram29_run0 0 0 3 5 (-89116408366095) false = box30493_5_gram29_left := by decide +kernel

private def box30493_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram29_run0 0 0 3 5 (-89116408366095) true).map Grid.toRows)
private def box30493_5_gram29_right : Option (Grid 12) := box30493_5_gram29_rightRows.map Grid.ofRows
private theorem box30493_5_gram29_right_eq : splitChild? row30493Orientation.signs box30493_5_gram29_run0 0 0 3 5 (-89116408366095) true = box30493_5_gram29_right := by decide +kernel

private def box30493_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram29_left.bind (run row30493Orientation.signs 12 0xb860865071208073983287322150b0758253605275325032))).map Grid.toRows)
private def box30493_5_gram30_run0 : Option (Grid 12) := box30493_5_gram30_run0Rows.map Grid.ofRows
private theorem box30493_5_gram30_run0_eq : (box30493_5_gram29_left.bind (run row30493Orientation.signs 12 0xb860865071208073983287322150b0758253605275325032)) = box30493_5_gram30_run0 := by decide +kernel

private theorem box30493_5_gram30_run : box30493_5_gram29_left.bind (run row30493Orientation.signs 12 0xb860865071208073983287322150b0758253605275325032) = box30493_5_gram30_run0 :=
  box30493_5_gram30_run0_eq

private def box30493_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram30_run0 0 0 3 5 (-100805217387497) false).map Grid.toRows)
private def box30493_5_gram30_left : Option (Grid 12) := box30493_5_gram30_leftRows.map Grid.ofRows
private theorem box30493_5_gram30_left_eq : splitChild? row30493Orientation.signs box30493_5_gram30_run0 0 0 3 5 (-100805217387497) false = box30493_5_gram30_left := by decide +kernel

private def box30493_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram30_run0 0 0 3 5 (-100805217387497) true).map Grid.toRows)
private def box30493_5_gram30_right : Option (Grid 12) := box30493_5_gram30_rightRows.map Grid.ofRows
private theorem box30493_5_gram30_right_eq : splitChild? row30493Orientation.signs box30493_5_gram30_run0 0 0 3 5 (-100805217387497) true = box30493_5_gram30_right := by decide +kernel

private def box30493_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram30_left.bind (run row30493Orientation.signs 32 0x98429832428142313180218084ba81ba9286a185b175a5b3817343929832b4314231b860b560b16081608650712031204210a3b89286b3756175b075807398538732763243914031b860b560716086507650215091753175b07595638653825363526052953275325032))).map Grid.toRows)
private def box30493_5_gram31_run0 : Option (Grid 12) := box30493_5_gram31_run0Rows.map Grid.ofRows
private theorem box30493_5_gram31_run0_eq : (box30493_5_gram30_left.bind (run row30493Orientation.signs 32 0x98429832428142313180218084ba81ba9286a185b175a5b3817343929832b4314231b860b560b16081608650712031204210a3b89286b3756175b075807398538732763243914031b860b560716086507650215091753175b07595638653825363526052953275325032)) = box30493_5_gram31_run0 := by decide +kernel

private def box30493_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram31_run0.bind (run row30493Orientation.signs 21 0x98429832428142313180218084ba81ba9286a185b175a5b3817343929832b4314231b860b560b1608160))).map Grid.toRows)
private def box30493_5_gram31_run32 : Option (Grid 12) := box30493_5_gram31_run32Rows.map Grid.ofRows
private theorem box30493_5_gram31_run32_eq : (box30493_5_gram31_run0.bind (run row30493Orientation.signs 21 0x98429832428142313180218084ba81ba9286a185b175a5b3817343929832b4314231b860b560b1608160)) = box30493_5_gram31_run32 := by decide +kernel

private theorem box30493_5_gram31_run : box30493_5_gram30_left.bind (run row30493Orientation.signs 53 0x98429832428142313180218084ba81ba9286a185b175a5b3817343929832b4314231b860b560b16081608650712031204210a3b89286b3756175b075807398538732763243914031b860b560716086507650215091753175b07595638653825363526052953275325032) = box30493_5_gram31_run32 :=
  run_from_eq row30493Orientation.signs 32 21 0x98429832428142313180218084ba81ba9286a185b175a5b3817343929832b4314231b860b560b16081608650712031204210a3b89286b3756175b075807398538732763243914031b860b560716086507650215091753175b07595638653825363526052953275325032 box30493_5_gram31_run0_eq (box30493_5_gram31_run32_eq)

def box30493_5_gram31 : Tree 12 := .close 53 0x98429832428142313180218084ba81ba9286a185b175a5b3817343929832b4314231b860b560b16081608650712031204210a3b89286b3756175b075807398538732763243914031b860b560716086507650215091753175b07595638653825363526052953275325032
private theorem box30493_5_gram31_checked : box30493_5_gram31.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram30_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram31_run (by decide +kernel)

private def box30493_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram30_right.bind (run row30493Orientation.signs 22 0xa194a1b3a982a3829832a2b3a2833120a3b892b6b896b975b375b175917598639563b2638653825363527532))).map Grid.toRows)
private def box30493_5_gram32_run0 : Option (Grid 12) := box30493_5_gram32_run0Rows.map Grid.ofRows
private theorem box30493_5_gram32_run0_eq : (box30493_5_gram30_right.bind (run row30493Orientation.signs 22 0xa194a1b3a982a3829832a2b3a2833120a3b892b6b896b975b375b175917598639563b2638653825363527532)) = box30493_5_gram32_run0 := by decide +kernel

private theorem box30493_5_gram32_run : box30493_5_gram30_right.bind (run row30493Orientation.signs 22 0xa194a1b3a982a3829832a2b3a2833120a3b892b6b896b975b375b175917598639563b2638653825363527532) = box30493_5_gram32_run0 :=
  box30493_5_gram32_run0_eq

def box30493_5_gram32 : Tree 12 := .close 22 0xa194a1b3a982a3829832a2b3a2833120a3b892b6b896b975b375b175917598639563b2638653825363527532
private theorem box30493_5_gram32_checked : box30493_5_gram32.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram30_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram32_run (by decide +kernel)

def box30493_5_gram30 : Tree 12 := .split 12 0xb860865071208073983287322150b0758253605275325032 3 5 (-100805217387497) box30493_5_gram31 box30493_5_gram32
private theorem box30493_5_gram30_checked : box30493_5_gram30.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram29_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram30_run box30493_5_gram30_left_eq box30493_5_gram30_right_eq box30493_5_gram31_checked box30493_5_gram32_checked

private def box30493_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram29_right.bind (run row30493Orientation.signs 31 0x9532b5607160a2b792b66175b075a7b37160a3b876b5b975b375b832983287327632b860b560b375b0758073b26387538653825363526052953275325032))).map Grid.toRows)
private def box30493_5_gram33_run0 : Option (Grid 12) := box30493_5_gram33_run0Rows.map Grid.ofRows
private theorem box30493_5_gram33_run0_eq : (box30493_5_gram29_right.bind (run row30493Orientation.signs 31 0x9532b5607160a2b792b66175b075a7b37160a3b876b5b975b375b832983287327632b860b560b375b0758073b26387538653825363526052953275325032)) = box30493_5_gram33_run0 := by decide +kernel

private theorem box30493_5_gram33_run : box30493_5_gram29_right.bind (run row30493Orientation.signs 31 0x9532b5607160a2b792b66175b075a7b37160a3b876b5b975b375b832983287327632b860b560b375b0758073b26387538653825363526052953275325032) = box30493_5_gram33_run0 :=
  box30493_5_gram33_run0_eq

private def box30493_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram33_run0 0 0 3 5 (-77427599344694) false).map Grid.toRows)
private def box30493_5_gram33_left : Option (Grid 12) := box30493_5_gram33_leftRows.map Grid.ofRows
private theorem box30493_5_gram33_left_eq : splitChild? row30493Orientation.signs box30493_5_gram33_run0 0 0 3 5 (-77427599344694) false = box30493_5_gram33_left := by decide +kernel

private def box30493_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram33_run0 0 0 3 5 (-77427599344694) true).map Grid.toRows)
private def box30493_5_gram33_right : Option (Grid 12) := box30493_5_gram33_rightRows.map Grid.ofRows
private theorem box30493_5_gram33_right_eq : splitChild? row30493Orientation.signs box30493_5_gram33_run0 0 0 3 5 (-77427599344694) true = box30493_5_gram33_right := by decide +kernel

private def box30493_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram33_left.bind (run row30493Orientation.signs 32 0xb1a8a185b175a194a5b3b853a9829832b860b56081607160a3b892b6b896b37591756175b075a2b376838073b5639563b263b953b85397538753865382536352605275325032))).map Grid.toRows)
private def box30493_5_gram34_run0 : Option (Grid 12) := box30493_5_gram34_run0Rows.map Grid.ofRows
private theorem box30493_5_gram34_run0_eq : (box30493_5_gram33_left.bind (run row30493Orientation.signs 32 0xb1a8a185b175a194a5b3b853a9829832b860b56081607160a3b892b6b896b37591756175b075a2b376838073b5639563b263b953b85397538753865382536352605275325032)) = box30493_5_gram34_run0 := by decide +kernel

private def box30493_5_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram34_run0.bind (run row30493Orientation.signs 3 0xb1a8a185b175))).map Grid.toRows)
private def box30493_5_gram34_run32 : Option (Grid 12) := box30493_5_gram34_run32Rows.map Grid.ofRows
private theorem box30493_5_gram34_run32_eq : (box30493_5_gram34_run0.bind (run row30493Orientation.signs 3 0xb1a8a185b175)) = box30493_5_gram34_run32 := by decide +kernel

private theorem box30493_5_gram34_run : box30493_5_gram33_left.bind (run row30493Orientation.signs 35 0xb1a8a185b175a194a5b3b853a9829832b860b56081607160a3b892b6b896b37591756175b075a2b376838073b5639563b263b953b85397538753865382536352605275325032) = box30493_5_gram34_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0xb1a8a185b175a194a5b3b853a9829832b860b56081607160a3b892b6b896b37591756175b075a2b376838073b5639563b263b953b85397538753865382536352605275325032 box30493_5_gram34_run0_eq (box30493_5_gram34_run32_eq)

def box30493_5_gram34 : Tree 12 := .close 35 0xb1a8a185b175a194a5b3b853a9829832b860b56081607160a3b892b6b896b37591756175b075a2b376838073b5639563b263b953b85397538753865382536352605275325032
private theorem box30493_5_gram34_checked : box30493_5_gram34.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram33_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram34_run (by decide +kernel)

private def box30493_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram33_right.bind (run row30493Orientation.signs 32 0xb1a8a185b175a194a5b3a982b8329832b86081607160a3b892b6b896b37591756175a2b38073b5639563b263b953b85386537653825363526052953275325032))).map Grid.toRows)
private def box30493_5_gram35_run0 : Option (Grid 12) := box30493_5_gram35_run0Rows.map Grid.ofRows
private theorem box30493_5_gram35_run0_eq : (box30493_5_gram33_right.bind (run row30493Orientation.signs 32 0xb1a8a185b175a194a5b3a982b8329832b86081607160a3b892b6b896b37591756175a2b38073b5639563b263b953b85386537653825363526052953275325032)) = box30493_5_gram35_run0 := by decide +kernel

private theorem box30493_5_gram35_run : box30493_5_gram33_right.bind (run row30493Orientation.signs 32 0xb1a8a185b175a194a5b3a982b8329832b86081607160a3b892b6b896b37591756175a2b38073b5639563b263b953b85386537653825363526052953275325032) = box30493_5_gram35_run0 :=
  box30493_5_gram35_run0_eq

def box30493_5_gram35 : Tree 12 := .close 32 0xb1a8a185b175a194a5b3a982b8329832b86081607160a3b892b6b896b37591756175a2b38073b5639563b263b953b85386537653825363526052953275325032
private theorem box30493_5_gram35_checked : box30493_5_gram35.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram35_run (by decide +kernel)

def box30493_5_gram33 : Tree 12 := .split 31 0x9532b5607160a2b792b66175b075a7b37160a3b876b5b975b375b832983287327632b860b560b375b0758073b26387538653825363526052953275325032 3 5 (-77427599344694) box30493_5_gram34 box30493_5_gram35
private theorem box30493_5_gram33_checked : box30493_5_gram33.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram29_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram33_run box30493_5_gram33_left_eq box30493_5_gram33_right_eq box30493_5_gram34_checked box30493_5_gram35_checked

def box30493_5_gram29 : Tree 12 := .split 15 0x3270957676b5763275327032327070323270956363527032327070323270 3 5 (-89116408366095) box30493_5_gram30 box30493_5_gram33
private theorem box30493_5_gram29_checked : box30493_5_gram29.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram29_run box30493_5_gram29_left_eq box30493_5_gram29_right_eq box30493_5_gram30_checked box30493_5_gram33_checked

private def box30493_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram28_right.bind (run row30493Orientation.signs 14 0xb365b563635253b6b3656352b532327053b6b365b263635270323270))).map Grid.toRows)
private def box30493_5_gram36_run0 : Option (Grid 12) := box30493_5_gram36_run0Rows.map Grid.ofRows
private theorem box30493_5_gram36_run0_eq : (box30493_5_gram28_right.bind (run row30493Orientation.signs 14 0xb365b563635253b6b3656352b532327053b6b365b263635270323270)) = box30493_5_gram36_run0 := by decide +kernel

private theorem box30493_5_gram36_run : box30493_5_gram28_right.bind (run row30493Orientation.signs 14 0xb365b563635253b6b3656352b532327053b6b365b263635270323270) = box30493_5_gram36_run0 :=
  box30493_5_gram36_run0_eq

def box30493_5_gram36 : Tree 12 := .close 14 0xb365b563635253b6b3656352b532327053b6b365b263635270323270
private theorem box30493_5_gram36_checked : box30493_5_gram36.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram36_run (by decide +kernel)

def box30493_5_gram28 : Tree 12 := .split 6 0x703232707032327087207032 3 5 (-65738790323292) box30493_5_gram29 box30493_5_gram36
theorem box30493_5_gram28_checked : box30493_5_gram28.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram28_run box30493_5_gram28_left_eq box30493_5_gram28_right_eq box30493_5_gram29_checked box30493_5_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
