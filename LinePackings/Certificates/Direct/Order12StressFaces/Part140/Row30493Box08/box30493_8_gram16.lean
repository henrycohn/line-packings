module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.Bounds

/-! # Gram checks for row 30493 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram15_left.bind (run row30493Orientation.signs 12 0x703232707032327070323270703232708720703232707032))).map Grid.toRows)
private def box30493_8_gram16_run0 : Option (Grid 12) := box30493_8_gram16_run0Rows.map Grid.ofRows
private theorem box30493_8_gram16_run0_eq : (box30493_8_gram15_left.bind (run row30493Orientation.signs 12 0x703232707032327070323270703232708720703232707032)) = box30493_8_gram16_run0 := by decide +kernel

private theorem box30493_8_gram16_run : box30493_8_gram15_left.bind (run row30493Orientation.signs 12 0x703232707032327070323270703232708720703232707032) = box30493_8_gram16_run0 :=
  box30493_8_gram16_run0_eq

private def box30493_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram16_run0 0 0 3 5 (-68451477373796) false).map Grid.toRows)
private def box30493_8_gram16_left : Option (Grid 12) := box30493_8_gram16_leftRows.map Grid.ofRows
private theorem box30493_8_gram16_left_eq : splitChild? row30493Orientation.signs box30493_8_gram16_run0 0 0 3 5 (-68451477373796) false = box30493_8_gram16_left := by decide +kernel

private def box30493_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram16_run0 0 0 3 5 (-68451477373796) true).map Grid.toRows)
private def box30493_8_gram16_right : Option (Grid 12) := box30493_8_gram16_rightRows.map Grid.ofRows
private theorem box30493_8_gram16_right_eq : splitChild? row30493Orientation.signs box30493_8_gram16_run0 0 0 3 5 (-68451477373796) true = box30493_8_gram16_right := by decide +kernel

private def box30493_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram16_left.bind (run row30493Orientation.signs 5 0x32707032327070323270))).map Grid.toRows)
private def box30493_8_gram17_run0 : Option (Grid 12) := box30493_8_gram17_run0Rows.map Grid.ofRows
private theorem box30493_8_gram17_run0_eq : (box30493_8_gram16_left.bind (run row30493Orientation.signs 5 0x32707032327070323270)) = box30493_8_gram17_run0 := by decide +kernel

private theorem box30493_8_gram17_run : box30493_8_gram16_left.bind (run row30493Orientation.signs 5 0x32707032327070323270) = box30493_8_gram17_run0 :=
  box30493_8_gram17_run0_eq

private def box30493_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram17_run0 0 0 3 5 (-91561698861648) false).map Grid.toRows)
private def box30493_8_gram17_left : Option (Grid 12) := box30493_8_gram17_leftRows.map Grid.ofRows
private theorem box30493_8_gram17_left_eq : splitChild? row30493Orientation.signs box30493_8_gram17_run0 0 0 3 5 (-91561698861648) false = box30493_8_gram17_left := by decide +kernel

private def box30493_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram17_run0 0 0 3 5 (-91561698861648) true).map Grid.toRows)
private def box30493_8_gram17_right : Option (Grid 12) := box30493_8_gram17_rightRows.map Grid.ofRows
private theorem box30493_8_gram17_right_eq : splitChild? row30493Orientation.signs box30493_8_gram17_run0 0 0 3 5 (-91561698861648) true = box30493_8_gram17_right := by decide +kernel

private def box30493_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram17_left.bind (run row30493Orientation.signs 12 0xb860865071208073983287322150b0758253605275325032))).map Grid.toRows)
private def box30493_8_gram18_run0 : Option (Grid 12) := box30493_8_gram18_run0Rows.map Grid.ofRows
private theorem box30493_8_gram18_run0_eq : (box30493_8_gram17_left.bind (run row30493Orientation.signs 12 0xb860865071208073983287322150b0758253605275325032)) = box30493_8_gram18_run0 := by decide +kernel

private theorem box30493_8_gram18_run : box30493_8_gram17_left.bind (run row30493Orientation.signs 12 0xb860865071208073983287322150b0758253605275325032) = box30493_8_gram18_run0 :=
  box30493_8_gram18_run0_eq

private def box30493_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram18_run0 0 0 3 5 (-103116809605574) false).map Grid.toRows)
private def box30493_8_gram18_left : Option (Grid 12) := box30493_8_gram18_leftRows.map Grid.ofRows
private theorem box30493_8_gram18_left_eq : splitChild? row30493Orientation.signs box30493_8_gram18_run0 0 0 3 5 (-103116809605574) false = box30493_8_gram18_left := by decide +kernel

private def box30493_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram18_run0 0 0 3 5 (-103116809605574) true).map Grid.toRows)
private def box30493_8_gram18_right : Option (Grid 12) := box30493_8_gram18_rightRows.map Grid.ofRows
private theorem box30493_8_gram18_right_eq : splitChild? row30493Orientation.signs box30493_8_gram18_run0 0 0 3 5 (-103116809605574) true = box30493_8_gram18_right := by decide +kernel

private def box30493_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram18_left.bind (run row30493Orientation.signs 32 0xa194a1b3a982a38298329286b375b1759175a2b3a28398329732b5608650b2307120a3b89286b276b3753175b0758073983287327632b860b560b075807395639263875386538253215363526052953275325032))).map Grid.toRows)
private def box30493_8_gram19_run0 : Option (Grid 12) := box30493_8_gram19_run0Rows.map Grid.ofRows
private theorem box30493_8_gram19_run0_eq : (box30493_8_gram18_left.bind (run row30493Orientation.signs 32 0xa194a1b3a982a38298329286b375b1759175a2b3a28398329732b5608650b2307120a3b89286b276b3753175b0758073983287327632b860b560b075807395639263875386538253215363526052953275325032)) = box30493_8_gram19_run0 := by decide +kernel

private def box30493_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram19_run0.bind (run row30493Orientation.signs 10 0xa194a1b3a982a38298329286b375b1759175a2b3))).map Grid.toRows)
private def box30493_8_gram19_run32 : Option (Grid 12) := box30493_8_gram19_run32Rows.map Grid.ofRows
private theorem box30493_8_gram19_run32_eq : (box30493_8_gram19_run0.bind (run row30493Orientation.signs 10 0xa194a1b3a982a38298329286b375b1759175a2b3)) = box30493_8_gram19_run32 := by decide +kernel

private theorem box30493_8_gram19_run : box30493_8_gram18_left.bind (run row30493Orientation.signs 42 0xa194a1b3a982a38298329286b375b1759175a2b3a28398329732b5608650b2307120a3b89286b276b3753175b0758073983287327632b860b560b075807395639263875386538253215363526052953275325032) = box30493_8_gram19_run32 :=
  run_from_eq row30493Orientation.signs 32 10 0xa194a1b3a982a38298329286b375b1759175a2b3a28398329732b5608650b2307120a3b89286b276b3753175b0758073983287327632b860b560b075807395639263875386538253215363526052953275325032 box30493_8_gram19_run0_eq (box30493_8_gram19_run32_eq)

def box30493_8_gram19 : Tree 12 := .close 42 0xa194a1b3a982a38298329286b375b1759175a2b3a28398329732b5608650b2307120a3b89286b276b3753175b0758073983287327632b860b560b075807395639263875386538253215363526052953275325032
private theorem box30493_8_gram19_checked : box30493_8_gram19.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram19_run (by decide +kernel)

private def box30493_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram18_right.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3b4534392a982a382547174314231b160712031204210928691756175b075a2b37493a283985397327632439154814031816071603160865021503120a3b8b8969286b975b375917561759783768398639563b26387538653825363526052953275325032))).map Grid.toRows)
private def box30493_8_gram20_run0 : Option (Grid 12) := box30493_8_gram20_run0Rows.map Grid.ofRows
private theorem box30493_8_gram20_run0_eq : (box30493_8_gram18_right.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3b4534392a982a382547174314231b160712031204210928691756175b075a2b37493a283985397327632439154814031816071603160865021503120a3b8b8969286b975b375917561759783768398639563b26387538653825363526052953275325032)) = box30493_8_gram20_run0 := by decide +kernel

private def box30493_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram20_run0.bind (run row30493Orientation.signs 21 0xb1a4a194a1b3b4534392a982a382547174314231b160712031204210928691756175b075a2b37493a283))).map Grid.toRows)
private def box30493_8_gram20_run32 : Option (Grid 12) := box30493_8_gram20_run32Rows.map Grid.ofRows
private theorem box30493_8_gram20_run32_eq : (box30493_8_gram20_run0.bind (run row30493Orientation.signs 21 0xb1a4a194a1b3b4534392a982a382547174314231b160712031204210928691756175b075a2b37493a283)) = box30493_8_gram20_run32 := by decide +kernel

private theorem box30493_8_gram20_run : box30493_8_gram18_right.bind (run row30493Orientation.signs 53 0xb1a4a194a1b3b4534392a982a382547174314231b160712031204210928691756175b075a2b37493a283985397327632439154814031816071603160865021503120a3b8b8969286b975b375917561759783768398639563b26387538653825363526052953275325032) = box30493_8_gram20_run32 :=
  run_from_eq row30493Orientation.signs 32 21 0xb1a4a194a1b3b4534392a982a382547174314231b160712031204210928691756175b075a2b37493a283985397327632439154814031816071603160865021503120a3b8b8969286b975b375917561759783768398639563b26387538653825363526052953275325032 box30493_8_gram20_run0_eq (box30493_8_gram20_run32_eq)

def box30493_8_gram20 : Tree 12 := .close 53 0xb1a4a194a1b3b4534392a982a382547174314231b160712031204210928691756175b075a2b37493a283985397327632439154814031816071603160865021503120a3b8b8969286b975b375917561759783768398639563b26387538653825363526052953275325032
private theorem box30493_8_gram20_checked : box30493_8_gram20.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram20_run (by decide +kernel)

def box30493_8_gram18 : Tree 12 := .split 12 0xb860865071208073983287322150b0758253605275325032 3 5 (-103116809605574) box30493_8_gram19 box30493_8_gram20
private theorem box30493_8_gram18_checked : box30493_8_gram18.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram18_run box30493_8_gram18_left_eq box30493_8_gram18_right_eq box30493_8_gram19_checked box30493_8_gram20_checked

private def box30493_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram17_right.bind (run row30493Orientation.signs 20 0x84924231403171203120421092b6b975b375983297328732405121509563b2638253635275325032))).map Grid.toRows)
private def box30493_8_gram21_run0 : Option (Grid 12) := box30493_8_gram21_run0Rows.map Grid.ofRows
private theorem box30493_8_gram21_run0_eq : (box30493_8_gram17_right.bind (run row30493Orientation.signs 20 0x84924231403171203120421092b6b975b375983297328732405121509563b2638253635275325032)) = box30493_8_gram21_run0 := by decide +kernel

private theorem box30493_8_gram21_run : box30493_8_gram17_right.bind (run row30493Orientation.signs 20 0x84924231403171203120421092b6b975b375983297328732405121509563b2638253635275325032) = box30493_8_gram21_run0 :=
  box30493_8_gram21_run0_eq

private def box30493_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram21_run0 0 0 3 5 (-80006588117722) false).map Grid.toRows)
private def box30493_8_gram21_left : Option (Grid 12) := box30493_8_gram21_leftRows.map Grid.ofRows
private theorem box30493_8_gram21_left_eq : splitChild? row30493Orientation.signs box30493_8_gram21_run0 0 0 3 5 (-80006588117722) false = box30493_8_gram21_left := by decide +kernel

private def box30493_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram21_run0 0 0 3 5 (-80006588117722) true).map Grid.toRows)
private def box30493_8_gram21_right : Option (Grid 12) := box30493_8_gram21_rightRows.map Grid.ofRows
private theorem box30493_8_gram21_right_eq : splitChild? row30493Orientation.signs box30493_8_gram21_run0 0 0 3 5 (-80006588117722) true = box30493_8_gram21_right := by decide +kernel

private def box30493_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram21_left.bind (run row30493Orientation.signs 22 0xa194a1b3a982a3829832a2b3a283a3b892b6b896b975b375b1759175317598639563b8538653825363527532))).map Grid.toRows)
private def box30493_8_gram22_run0 : Option (Grid 12) := box30493_8_gram22_run0Rows.map Grid.ofRows
private theorem box30493_8_gram22_run0_eq : (box30493_8_gram21_left.bind (run row30493Orientation.signs 22 0xa194a1b3a982a3829832a2b3a283a3b892b6b896b975b375b1759175317598639563b8538653825363527532)) = box30493_8_gram22_run0 := by decide +kernel

private theorem box30493_8_gram22_run : box30493_8_gram21_left.bind (run row30493Orientation.signs 22 0xa194a1b3a982a3829832a2b3a283a3b892b6b896b975b375b1759175317598639563b8538653825363527532) = box30493_8_gram22_run0 :=
  box30493_8_gram22_run0_eq

def box30493_8_gram22 : Tree 12 := .close 22 0xa194a1b3a982a3829832a2b3a283a3b892b6b896b975b375b1759175317598639563b8538653825363527532
private theorem box30493_8_gram22_checked : box30493_8_gram22.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram22_run (by decide +kernel)

private def box30493_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram21_right.bind (run row30493Orientation.signs 32 0x42a34293a283a243a3924392a982a382a942983243b1a261a2314231a6803120a3b8a0b892b6b896b375b1756175b194a194a2b3a1b3a0b3a283a0838073b563b9534392b072b83287327632b432439142818160716021504210a3b892b6b896b375b1759175617576838073b5639563b263b953b8539753875386538253215363526052953275325032))).map Grid.toRows)
private def box30493_8_gram23_run0 : Option (Grid 12) := box30493_8_gram23_run0Rows.map Grid.ofRows
private theorem box30493_8_gram23_run0_eq : (box30493_8_gram21_right.bind (run row30493Orientation.signs 32 0x42a34293a283a243a3924392a982a382a942983243b1a261a2314231a6803120a3b8a0b892b6b896b375b1756175b194a194a2b3a1b3a0b3a283a0838073b563b9534392b072b83287327632b432439142818160716021504210a3b892b6b896b375b1759175617576838073b5639563b263b953b8539753875386538253215363526052953275325032)) = box30493_8_gram23_run0 := by decide +kernel

private def box30493_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram23_run0.bind (run row30493Orientation.signs 32 0x42a34293a283a243a3924392a982a382a942983243b1a261a2314231a6803120a3b8a0b892b6b896b375b1756175b194a194a2b3a1b3a0b3a283a0838073b563b9534392b072b8328732))).map Grid.toRows)
private def box30493_8_gram23_run32 : Option (Grid 12) := box30493_8_gram23_run32Rows.map Grid.ofRows
private theorem box30493_8_gram23_run32_eq : (box30493_8_gram23_run0.bind (run row30493Orientation.signs 32 0x42a34293a283a243a3924392a982a382a942983243b1a261a2314231a6803120a3b8a0b892b6b896b375b1756175b194a194a2b3a1b3a0b3a283a0838073b563b9534392b072b8328732)) = box30493_8_gram23_run32 := by decide +kernel

private def box30493_8_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram23_run32.bind (run row30493Orientation.signs 5 0x42a34293a283a243a392))).map Grid.toRows)
private def box30493_8_gram23_run64 : Option (Grid 12) := box30493_8_gram23_run64Rows.map Grid.ofRows
private theorem box30493_8_gram23_run64_eq : (box30493_8_gram23_run32.bind (run row30493Orientation.signs 5 0x42a34293a283a243a392)) = box30493_8_gram23_run64 := by decide +kernel

private theorem box30493_8_gram23_run : box30493_8_gram21_right.bind (run row30493Orientation.signs 69 0x42a34293a283a243a3924392a982a382a942983243b1a261a2314231a6803120a3b8a0b892b6b896b375b1756175b194a194a2b3a1b3a0b3a283a0838073b563b9534392b072b83287327632b432439142818160716021504210a3b892b6b896b375b1759175617576838073b5639563b263b953b8539753875386538253215363526052953275325032) = box30493_8_gram23_run64 :=
  run_from_eq row30493Orientation.signs 32 37 0x42a34293a283a243a3924392a982a382a942983243b1a261a2314231a6803120a3b8a0b892b6b896b375b1756175b194a194a2b3a1b3a0b3a283a0838073b563b9534392b072b83287327632b432439142818160716021504210a3b892b6b896b375b1759175617576838073b5639563b263b953b8539753875386538253215363526052953275325032 box30493_8_gram23_run0_eq (run_from_eq row30493Orientation.signs 32 5 0x42a34293a283a243a3924392a982a382a942983243b1a261a2314231a6803120a3b8a0b892b6b896b375b1756175b194a194a2b3a1b3a0b3a283a0838073b563b9534392b072b8328732 box30493_8_gram23_run32_eq (box30493_8_gram23_run64_eq))

def box30493_8_gram23 : Tree 12 := .close 69 0x42a34293a283a243a3924392a982a382a942983243b1a261a2314231a6803120a3b8a0b892b6b896b375b1756175b194a194a2b3a1b3a0b3a283a0838073b563b9534392b072b83287327632b432439142818160716021504210a3b892b6b896b375b1759175617576838073b5639563b263b953b8539753875386538253215363526052953275325032
private theorem box30493_8_gram23_checked : box30493_8_gram23.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram23_run (by decide +kernel)

def box30493_8_gram21 : Tree 12 := .split 20 0x84924231403171203120421092b6b975b375983297328732405121509563b2638253635275325032 3 5 (-80006588117722) box30493_8_gram22 box30493_8_gram23
private theorem box30493_8_gram21_checked : box30493_8_gram21.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram21_run box30493_8_gram21_left_eq box30493_8_gram21_right_eq box30493_8_gram22_checked box30493_8_gram23_checked

def box30493_8_gram17 : Tree 12 := .split 5 0x32707032327070323270 3 5 (-91561698861648) box30493_8_gram18 box30493_8_gram21
private theorem box30493_8_gram17_checked : box30493_8_gram17.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram17_run box30493_8_gram17_left_eq box30493_8_gram17_right_eq box30493_8_gram18_checked box30493_8_gram21_checked

private def box30493_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram16_right.bind (run row30493Orientation.signs 32 0xb941b431312021b5b1759175b365b194b563b95397534392635295327532b4314231b16071603160216021503120421053b692b676b563b5b17591756175b365b563b063b953635260527632b532953275325032439132707160316021507620312053b692b663b5b97591756175b365b5639753925363526052b53295327532703250326370327071602150762053b692b676b5b975b365b563635260527632b5329532753270325032327053b6b3655073b5639563b263b3626352973270323270))).map Grid.toRows)
private def box30493_8_gram24_run0 : Option (Grid 12) := box30493_8_gram24_run0Rows.map Grid.ofRows
private theorem box30493_8_gram24_run0_eq : (box30493_8_gram16_right.bind (run row30493Orientation.signs 32 0xb941b431312021b5b1759175b365b194b563b95397534392635295327532b4314231b16071603160216021503120421053b692b676b563b5b17591756175b365b563b063b953635260527632b532953275325032439132707160316021507620312053b692b663b5b97591756175b365b5639753925363526052b53295327532703250326370327071602150762053b692b676b5b975b365b563635260527632b5329532753270325032327053b6b3655073b5639563b263b3626352973270323270)) = box30493_8_gram24_run0 := by decide +kernel

private def box30493_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram24_run0.bind (run row30493Orientation.signs 32 0xb941b431312021b5b1759175b365b194b563b95397534392635295327532b4314231b16071603160216021503120421053b692b676b563b5b17591756175b365b563b063b953635260527632b532953275325032439132707160316021507620312053b692b663b5b97591756175b365b5639753925363526052b532953275327032))).map Grid.toRows)
private def box30493_8_gram24_run32 : Option (Grid 12) := box30493_8_gram24_run32Rows.map Grid.ofRows
private theorem box30493_8_gram24_run32_eq : (box30493_8_gram24_run0.bind (run row30493Orientation.signs 32 0xb941b431312021b5b1759175b365b194b563b95397534392635295327532b4314231b16071603160216021503120421053b692b676b563b5b17591756175b365b563b063b953635260527632b532953275325032439132707160316021507620312053b692b663b5b97591756175b365b5639753925363526052b532953275327032)) = box30493_8_gram24_run32 := by decide +kernel

private def box30493_8_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram24_run32.bind (run row30493Orientation.signs 32 0xb941b431312021b5b1759175b365b194b563b95397534392635295327532b4314231b16071603160216021503120421053b692b676b563b5b17591756175b365b563))).map Grid.toRows)
private def box30493_8_gram24_run64 : Option (Grid 12) := box30493_8_gram24_run64Rows.map Grid.ofRows
private theorem box30493_8_gram24_run64_eq : (box30493_8_gram24_run32.bind (run row30493Orientation.signs 32 0xb941b431312021b5b1759175b365b194b563b95397534392635295327532b4314231b16071603160216021503120421053b692b676b563b5b17591756175b365b563)) = box30493_8_gram24_run64 := by decide +kernel

private def box30493_8_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram24_run64.bind (run row30493Orientation.signs 1 0xb941))).map Grid.toRows)
private def box30493_8_gram24_run96 : Option (Grid 12) := box30493_8_gram24_run96Rows.map Grid.ofRows
private theorem box30493_8_gram24_run96_eq : (box30493_8_gram24_run64.bind (run row30493Orientation.signs 1 0xb941)) = box30493_8_gram24_run96 := by decide +kernel

private theorem box30493_8_gram24_run : box30493_8_gram16_right.bind (run row30493Orientation.signs 97 0xb941b431312021b5b1759175b365b194b563b95397534392635295327532b4314231b16071603160216021503120421053b692b676b563b5b17591756175b365b563b063b953635260527632b532953275325032439132707160316021507620312053b692b663b5b97591756175b365b5639753925363526052b53295327532703250326370327071602150762053b692b676b5b975b365b563635260527632b5329532753270325032327053b6b3655073b5639563b263b3626352973270323270) = box30493_8_gram24_run96 :=
  run_from_eq row30493Orientation.signs 32 65 0xb941b431312021b5b1759175b365b194b563b95397534392635295327532b4314231b16071603160216021503120421053b692b676b563b5b17591756175b365b563b063b953635260527632b532953275325032439132707160316021507620312053b692b663b5b97591756175b365b5639753925363526052b53295327532703250326370327071602150762053b692b676b5b975b365b563635260527632b5329532753270325032327053b6b3655073b5639563b263b3626352973270323270 box30493_8_gram24_run0_eq (run_from_eq row30493Orientation.signs 32 33 0xb941b431312021b5b1759175b365b194b563b95397534392635295327532b4314231b16071603160216021503120421053b692b676b563b5b17591756175b365b563b063b953635260527632b532953275325032439132707160316021507620312053b692b663b5b97591756175b365b5639753925363526052b532953275327032 box30493_8_gram24_run32_eq (run_from_eq row30493Orientation.signs 32 1 0xb941b431312021b5b1759175b365b194b563b95397534392635295327532b4314231b16071603160216021503120421053b692b676b563b5b17591756175b365b563 box30493_8_gram24_run64_eq (box30493_8_gram24_run96_eq)))

def box30493_8_gram24 : Tree 12 := .close 97 0xb941b431312021b5b1759175b365b194b563b95397534392635295327532b4314231b16071603160216021503120421053b692b676b563b5b17591756175b365b563b063b953635260527632b532953275325032439132707160316021507620312053b692b663b5b97591756175b365b5639753925363526052b53295327532703250326370327071602150762053b692b676b5b975b365b563635260527632b5329532753270325032327053b6b3655073b5639563b263b3626352973270323270
private theorem box30493_8_gram24_checked : box30493_8_gram24.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram24_run (by decide +kernel)

def box30493_8_gram16 : Tree 12 := .split 12 0x703232707032327070323270703232708720703232707032 3 5 (-68451477373796) box30493_8_gram17 box30493_8_gram24
theorem box30493_8_gram16_checked : box30493_8_gram16.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram16_run box30493_8_gram16_left_eq box30493_8_gram16_right_eq box30493_8_gram17_checked box30493_8_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
