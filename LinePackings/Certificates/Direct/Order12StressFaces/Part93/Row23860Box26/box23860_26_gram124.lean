module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.Bounds

/-! # Gram checks for row 23860 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_26_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram123_left.bind (run row23860Orientation.signs 13 0xa372703232404051954194b091b0b96061b57385425354b1b051))).map Grid.toRows)
private def box23860_26_gram124_run0 : Option (Grid 12) := box23860_26_gram124_run0Rows.map Grid.ofRows
private theorem box23860_26_gram124_run0_eq : (box23860_26_gram123_left.bind (run row23860Orientation.signs 13 0xa372703232404051954194b091b0b96061b57385425354b1b051)) = box23860_26_gram124_run0 := by decide +kernel

private theorem box23860_26_gram124_run : box23860_26_gram123_left.bind (run row23860Orientation.signs 13 0xa372703232404051954194b091b0b96061b57385425354b1b051) = box23860_26_gram124_run0 :=
  box23860_26_gram124_run0_eq

private def box23860_26_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram124_run0 0 0 0 5 (193440001017960) false).map Grid.toRows)
private def box23860_26_gram124_left : Option (Grid 12) := box23860_26_gram124_leftRows.map Grid.ofRows
private theorem box23860_26_gram124_left_eq : splitChild? row23860Orientation.signs box23860_26_gram124_run0 0 0 0 5 (193440001017960) false = box23860_26_gram124_left := by decide +kernel

private def box23860_26_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram124_run0 0 0 0 5 (193440001017960) true).map Grid.toRows)
private def box23860_26_gram124_right : Option (Grid 12) := box23860_26_gram124_rightRows.map Grid.ofRows
private theorem box23860_26_gram124_right_eq : splitChild? row23860Orientation.signs box23860_26_gram124_run0 0 0 0 5 (193440001017960) true = box23860_26_gram124_right := by decide +kernel

private def box23860_26_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram124_left.bind (run row23860Orientation.signs 32 0xa3b9a3b8a895a875a543a043a072ba40a3b9a3b8a895a875a5439543a243a043a07294a0ba40a3b9a3b8a895a875a5439543a243a043a07294a0ba40a3b8a875a543a243a043a072a3b9a24385b1ba40a3b9a043a07280b498b38153a243b960ba406340a3b9a072604285b164b0b960ba408153a243a043a072a395a543a2436042843285b1a39482b34253954394b064b0b9607120321080536052b3514351b051405121505310))).map Grid.toRows)
private def box23860_26_gram125_run0 : Option (Grid 12) := box23860_26_gram125_run0Rows.map Grid.ofRows
private theorem box23860_26_gram125_run0_eq : (box23860_26_gram124_left.bind (run row23860Orientation.signs 32 0xa3b9a3b8a895a875a543a043a072ba40a3b9a3b8a895a875a5439543a243a043a07294a0ba40a3b9a3b8a895a875a5439543a243a043a07294a0ba40a3b8a875a543a243a043a072a3b9a24385b1ba40a3b9a043a07280b498b38153a243b960ba406340a3b9a072604285b164b0b960ba408153a243a043a072a395a543a2436042843285b1a39482b34253954394b064b0b9607120321080536052b3514351b051405121505310)) = box23860_26_gram125_run0 := by decide +kernel

private def box23860_26_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram125_run0.bind (run row23860Orientation.signs 32 0xa3b9a3b8a895a875a543a043a072ba40a3b9a3b8a895a875a5439543a243a043a07294a0ba40a3b9a3b8a895a875a5439543a243a043a07294a0ba40a3b8a875a543a243a043a072a3b9a24385b1ba40a3b9a043a07280b498b38153a243b960ba406340a3b9a072))).map Grid.toRows)
private def box23860_26_gram125_run32 : Option (Grid 12) := box23860_26_gram125_run32Rows.map Grid.ofRows
private theorem box23860_26_gram125_run32_eq : (box23860_26_gram125_run0.bind (run row23860Orientation.signs 32 0xa3b9a3b8a895a875a543a043a072ba40a3b9a3b8a895a875a5439543a243a043a07294a0ba40a3b9a3b8a895a875a5439543a243a043a07294a0ba40a3b8a875a543a243a043a072a3b9a24385b1ba40a3b9a043a07280b498b38153a243b960ba406340a3b9a072)) = box23860_26_gram125_run32 := by decide +kernel

private def box23860_26_gram125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram125_run32.bind (run row23860Orientation.signs 20 0xa3b9a3b8a895a875a543a043a072ba40a3b9a3b8a895a875a5439543a243a043a07294a0ba40a3b9))).map Grid.toRows)
private def box23860_26_gram125_run64 : Option (Grid 12) := box23860_26_gram125_run64Rows.map Grid.ofRows
private theorem box23860_26_gram125_run64_eq : (box23860_26_gram125_run32.bind (run row23860Orientation.signs 20 0xa3b9a3b8a895a875a543a043a072ba40a3b9a3b8a895a875a5439543a243a043a07294a0ba40a3b9)) = box23860_26_gram125_run64 := by decide +kernel

private theorem box23860_26_gram125_run : box23860_26_gram124_left.bind (run row23860Orientation.signs 84 0xa3b9a3b8a895a875a543a043a072ba40a3b9a3b8a895a875a5439543a243a043a07294a0ba40a3b9a3b8a895a875a5439543a243a043a07294a0ba40a3b8a875a543a243a043a072a3b9a24385b1ba40a3b9a043a07280b498b38153a243b960ba406340a3b9a072604285b164b0b960ba408153a243a043a072a395a543a2436042843285b1a39482b34253954394b064b0b9607120321080536052b3514351b051405121505310) = box23860_26_gram125_run64 :=
  run_from_eq row23860Orientation.signs 32 52 0xa3b9a3b8a895a875a543a043a072ba40a3b9a3b8a895a875a5439543a243a043a07294a0ba40a3b9a3b8a895a875a5439543a243a043a07294a0ba40a3b8a875a543a243a043a072a3b9a24385b1ba40a3b9a043a07280b498b38153a243b960ba406340a3b9a072604285b164b0b960ba408153a243a043a072a395a543a2436042843285b1a39482b34253954394b064b0b9607120321080536052b3514351b051405121505310 box23860_26_gram125_run0_eq (run_from_eq row23860Orientation.signs 32 20 0xa3b9a3b8a895a875a543a043a072ba40a3b9a3b8a895a875a5439543a243a043a07294a0ba40a3b9a3b8a895a875a5439543a243a043a07294a0ba40a3b8a875a543a243a043a072a3b9a24385b1ba40a3b9a043a07280b498b38153a243b960ba406340a3b9a072 box23860_26_gram125_run32_eq (box23860_26_gram125_run64_eq))

private def box23860_26_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram125_run64 0 0 1 11 (95748752092784) false).map Grid.toRows)
private def box23860_26_gram125_left : Option (Grid 12) := box23860_26_gram125_leftRows.map Grid.ofRows
private theorem box23860_26_gram125_left_eq : splitChild? row23860Orientation.signs box23860_26_gram125_run64 0 0 1 11 (95748752092784) false = box23860_26_gram125_left := by decide +kernel

private def box23860_26_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram125_run64 0 0 1 11 (95748752092784) true).map Grid.toRows)
private def box23860_26_gram125_right : Option (Grid 12) := box23860_26_gram125_rightRows.map Grid.ofRows
private theorem box23860_26_gram125_right_eq : splitChild? row23860Orientation.signs box23860_26_gram125_run64 0 0 1 11 (95748752092784) true = box23860_26_gram125_right := by decide +kernel

private def box23860_26_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram125_left.bind (run row23860Orientation.signs 32 0xb09880a7a08770a6a07698a5a895a87585b480b4a06498b395a3a693b963a643a54395436043634260427632843243514051762194b064b061b0b96032408430b310a3b963a9a3b882a773a5a8957385a87598b382b380b34253a5439543a243713285b154b1b351b251b051a6b094a0ba40))).map Grid.toRows)
private def box23860_26_gram126_run0 : Option (Grid 12) := box23860_26_gram126_run0Rows.map Grid.ofRows
private theorem box23860_26_gram126_run0_eq : (box23860_26_gram125_left.bind (run row23860Orientation.signs 32 0xb09880a7a08770a6a07698a5a895a87585b480b4a06498b395a3a693b963a643a54395436043634260427632843243514051762194b064b061b0b96032408430b310a3b963a9a3b882a773a5a8957385a87598b382b380b34253a5439543a243713285b154b1b351b251b051a6b094a0ba40)) = box23860_26_gram126_run0 := by decide +kernel

private def box23860_26_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram126_run0.bind (run row23860Orientation.signs 25 0xb09880a7a08770a6a07698a5a895a87585b480b4a06498b395a3a693b963a643a54395436043634260427632843243514051))).map Grid.toRows)
private def box23860_26_gram126_run32 : Option (Grid 12) := box23860_26_gram126_run32Rows.map Grid.ofRows
private theorem box23860_26_gram126_run32_eq : (box23860_26_gram126_run0.bind (run row23860Orientation.signs 25 0xb09880a7a08770a6a07698a5a895a87585b480b4a06498b395a3a693b963a643a54395436043634260427632843243514051)) = box23860_26_gram126_run32 := by decide +kernel

private theorem box23860_26_gram126_run : box23860_26_gram125_left.bind (run row23860Orientation.signs 57 0xb09880a7a08770a6a07698a5a895a87585b480b4a06498b395a3a693b963a643a54395436043634260427632843243514051762194b064b061b0b96032408430b310a3b963a9a3b882a773a5a8957385a87598b382b380b34253a5439543a243713285b154b1b351b251b051a6b094a0ba40) = box23860_26_gram126_run32 :=
  run_from_eq row23860Orientation.signs 32 25 0xb09880a7a08770a6a07698a5a895a87585b480b4a06498b395a3a693b963a643a54395436043634260427632843243514051762194b064b061b0b96032408430b310a3b963a9a3b882a773a5a8957385a87598b382b380b34253a5439543a243713285b154b1b351b251b051a6b094a0ba40 box23860_26_gram126_run0_eq (box23860_26_gram126_run32_eq)

def box23860_26_gram126 : Tree 12 := .close 57 0xb09880a7a08770a6a07698a5a895a87585b480b4a06498b395a3a693b963a643a54395436043634260427632843243514051762194b064b061b0b96032408430b310a3b963a9a3b882a773a5a8957385a87598b382b380b34253a5439543a243713285b154b1b351b251b051a6b094a0ba40
private theorem box23860_26_gram126_checked : box23860_26_gram126.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram125_left = true :=
  Tree.checkToFrom_close_eq box23860_26_gram126_run (by decide +kernel)

private def box23860_26_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram125_right.bind (run row23860Orientation.signs 32 0x71a6718676a4a16486b3a693763274328132613243517621a6b064b07420b310a3b963a9a3b882a773a5a895a875a1b498b385b382b34253a5439543a243713254b1b351b251b051a6b061b094a0ba40))).map Grid.toRows)
private def box23860_26_gram127_run0 : Option (Grid 12) := box23860_26_gram127_run0Rows.map Grid.ofRows
private theorem box23860_26_gram127_run0_eq : (box23860_26_gram125_right.bind (run row23860Orientation.signs 32 0x71a6718676a4a16486b3a693763274328132613243517621a6b064b07420b310a3b963a9a3b882a773a5a895a875a1b498b385b382b34253a5439543a243713254b1b351b251b051a6b061b094a0ba40)) = box23860_26_gram127_run0 := by decide +kernel

private def box23860_26_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram127_run0.bind (run row23860Orientation.signs 8 0x71a6718676a4a16486b3a69376327432))).map Grid.toRows)
private def box23860_26_gram127_run32 : Option (Grid 12) := box23860_26_gram127_run32Rows.map Grid.ofRows
private theorem box23860_26_gram127_run32_eq : (box23860_26_gram127_run0.bind (run row23860Orientation.signs 8 0x71a6718676a4a16486b3a69376327432)) = box23860_26_gram127_run32 := by decide +kernel

private theorem box23860_26_gram127_run : box23860_26_gram125_right.bind (run row23860Orientation.signs 40 0x71a6718676a4a16486b3a693763274328132613243517621a6b064b07420b310a3b963a9a3b882a773a5a895a875a1b498b385b382b34253a5439543a243713254b1b351b251b051a6b061b094a0ba40) = box23860_26_gram127_run32 :=
  run_from_eq row23860Orientation.signs 32 8 0x71a6718676a4a16486b3a693763274328132613243517621a6b064b07420b310a3b963a9a3b882a773a5a895a875a1b498b385b382b34253a5439543a243713254b1b351b251b051a6b061b094a0ba40 box23860_26_gram127_run0_eq (box23860_26_gram127_run32_eq)

def box23860_26_gram127 : Tree 12 := .close 40 0x71a6718676a4a16486b3a693763274328132613243517621a6b064b07420b310a3b963a9a3b882a773a5a895a875a1b498b385b382b34253a5439543a243713254b1b351b251b051a6b061b094a0ba40
private theorem box23860_26_gram127_checked : box23860_26_gram127.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram125_right = true :=
  Tree.checkToFrom_close_eq box23860_26_gram127_run (by decide +kernel)

def box23860_26_gram125 : Tree 12 := .split 84 0xa3b9a3b8a895a875a543a043a072ba40a3b9a3b8a895a875a5439543a243a043a07294a0ba40a3b9a3b8a895a875a5439543a243a043a07294a0ba40a3b8a875a543a243a043a072a3b9a24385b1ba40a3b9a043a07280b498b38153a243b960ba406340a3b9a072604285b164b0b960ba408153a243a043a072a395a543a2436042843285b1a39482b34253954394b064b0b9607120321080536052b3514351b051405121505310 1 11 (95748752092784) box23860_26_gram126 box23860_26_gram127
private theorem box23860_26_gram125_checked : box23860_26_gram125.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram124_left = true :=
  Tree.checkToFrom_split_eq box23860_26_gram125_run box23860_26_gram125_left_eq box23860_26_gram125_right_eq box23860_26_gram126_checked box23860_26_gram127_checked

private def box23860_26_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram124_right.bind (run row23860Orientation.signs 32 0xa3b9a3b8a895a875a543a243a043a072ba40a3b9a3b8a895a875a5439543a243a043a072b960ba40a3b9a3b8a895a87598b3a543a243a043604294b064b0b960a3b98153604285b164b0ba40a043a0728153a243843285b1a3b9b960ba4032408153a043a07260428430a39580b482534253a543a2433240a3954253a5439543843285b194b064b0b9603240a395825342538153a543954385b194b08153b3514351b05140519531215095405310))).map Grid.toRows)
private def box23860_26_gram128_run0 : Option (Grid 12) := box23860_26_gram128_run0Rows.map Grid.ofRows
private theorem box23860_26_gram128_run0_eq : (box23860_26_gram124_right.bind (run row23860Orientation.signs 32 0xa3b9a3b8a895a875a543a243a043a072ba40a3b9a3b8a895a875a5439543a243a043a072b960ba40a3b9a3b8a895a87598b3a543a243a043604294b064b0b960a3b98153604285b164b0ba40a043a0728153a243843285b1a3b9b960ba4032408153a043a07260428430a39580b482534253a543a2433240a3954253a5439543843285b194b064b0b9603240a395825342538153a543954385b194b08153b3514351b05140519531215095405310)) = box23860_26_gram128_run0 := by decide +kernel

private def box23860_26_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram128_run0.bind (run row23860Orientation.signs 32 0xa3b9a3b8a895a875a543a243a043a072ba40a3b9a3b8a895a875a5439543a243a043a072b960ba40a3b9a3b8a895a87598b3a543a243a043604294b064b0b960a3b98153604285b164b0ba40a043a0728153a243843285b1a3b9b960ba4032408153a043a07260428430a39580b4))).map Grid.toRows)
private def box23860_26_gram128_run32 : Option (Grid 12) := box23860_26_gram128_run32Rows.map Grid.ofRows
private theorem box23860_26_gram128_run32_eq : (box23860_26_gram128_run0.bind (run row23860Orientation.signs 32 0xa3b9a3b8a895a875a543a243a043a072ba40a3b9a3b8a895a875a5439543a243a043a072b960ba40a3b9a3b8a895a87598b3a543a243a043604294b064b0b960a3b98153604285b164b0ba40a043a0728153a243843285b1a3b9b960ba4032408153a043a07260428430a39580b4)) = box23860_26_gram128_run32 := by decide +kernel

private def box23860_26_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram128_run32.bind (run row23860Orientation.signs 23 0xa3b9a3b8a895a875a543a243a043a072ba40a3b9a3b8a895a875a5439543a243a043a072b960ba40a3b9a3b8a895))).map Grid.toRows)
private def box23860_26_gram128_run64 : Option (Grid 12) := box23860_26_gram128_run64Rows.map Grid.ofRows
private theorem box23860_26_gram128_run64_eq : (box23860_26_gram128_run32.bind (run row23860Orientation.signs 23 0xa3b9a3b8a895a875a543a243a043a072ba40a3b9a3b8a895a875a5439543a243a043a072b960ba40a3b9a3b8a895)) = box23860_26_gram128_run64 := by decide +kernel

private theorem box23860_26_gram128_run : box23860_26_gram124_right.bind (run row23860Orientation.signs 87 0xa3b9a3b8a895a875a543a243a043a072ba40a3b9a3b8a895a875a5439543a243a043a072b960ba40a3b9a3b8a895a87598b3a543a243a043604294b064b0b960a3b98153604285b164b0ba40a043a0728153a243843285b1a3b9b960ba4032408153a043a07260428430a39580b482534253a543a2433240a3954253a5439543843285b194b064b0b9603240a395825342538153a543954385b194b08153b3514351b05140519531215095405310) = box23860_26_gram128_run64 :=
  run_from_eq row23860Orientation.signs 32 55 0xa3b9a3b8a895a875a543a243a043a072ba40a3b9a3b8a895a875a5439543a243a043a072b960ba40a3b9a3b8a895a87598b3a543a243a043604294b064b0b960a3b98153604285b164b0ba40a043a0728153a243843285b1a3b9b960ba4032408153a043a07260428430a39580b482534253a543a2433240a3954253a5439543843285b194b064b0b9603240a395825342538153a543954385b194b08153b3514351b05140519531215095405310 box23860_26_gram128_run0_eq (run_from_eq row23860Orientation.signs 32 23 0xa3b9a3b8a895a875a543a243a043a072ba40a3b9a3b8a895a875a5439543a243a043a072b960ba40a3b9a3b8a895a87598b3a543a243a043604294b064b0b960a3b98153604285b164b0ba40a043a0728153a243843285b1a3b9b960ba4032408153a043a07260428430a39580b4 box23860_26_gram128_run32_eq (box23860_26_gram128_run64_eq))

private def box23860_26_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram128_run64 0 0 1 11 (95748752092784) false).map Grid.toRows)
private def box23860_26_gram128_left : Option (Grid 12) := box23860_26_gram128_leftRows.map Grid.ofRows
private theorem box23860_26_gram128_left_eq : splitChild? row23860Orientation.signs box23860_26_gram128_run64 0 0 1 11 (95748752092784) false = box23860_26_gram128_left := by decide +kernel

private def box23860_26_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram128_run64 0 0 1 11 (95748752092784) true).map Grid.toRows)
private def box23860_26_gram128_right : Option (Grid 12) := box23860_26_gram128_rightRows.map Grid.ofRows
private theorem box23860_26_gram128_right_eq : splitChild? row23860Orientation.signs box23860_26_gram128_run64 0 0 1 11 (95748752092784) true = box23860_26_gram128_right := by decide +kernel

private def box23860_26_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram128_left.bind (run row23860Orientation.signs 32 0x643063a943a9a3b8a87585b4a643a5436342604284324351405194b064b0b960ba4032408430b310a3b963a9a3b882a7a895a87580b498b382b34253a5439543a243a043a07285b154b1b351b251b051a6b0ba40))).map Grid.toRows)
private def box23860_26_gram129_run0 : Option (Grid 12) := box23860_26_gram129_run0Rows.map Grid.ofRows
private theorem box23860_26_gram129_run0_eq : (box23860_26_gram128_left.bind (run row23860Orientation.signs 32 0x643063a943a9a3b8a87585b4a643a5436342604284324351405194b064b0b960ba4032408430b310a3b963a9a3b882a7a895a87580b498b382b34253a5439543a243a043a07285b154b1b351b251b051a6b0ba40)) = box23860_26_gram129_run0 := by decide +kernel

private def box23860_26_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram129_run0.bind (run row23860Orientation.signs 10 0x643063a943a9a3b8a87585b4a643a54363426042))).map Grid.toRows)
private def box23860_26_gram129_run32 : Option (Grid 12) := box23860_26_gram129_run32Rows.map Grid.ofRows
private theorem box23860_26_gram129_run32_eq : (box23860_26_gram129_run0.bind (run row23860Orientation.signs 10 0x643063a943a9a3b8a87585b4a643a54363426042)) = box23860_26_gram129_run32 := by decide +kernel

private theorem box23860_26_gram129_run : box23860_26_gram128_left.bind (run row23860Orientation.signs 42 0x643063a943a9a3b8a87585b4a643a5436342604284324351405194b064b0b960ba4032408430b310a3b963a9a3b882a7a895a87580b498b382b34253a5439543a243a043a07285b154b1b351b251b051a6b0ba40) = box23860_26_gram129_run32 :=
  run_from_eq row23860Orientation.signs 32 10 0x643063a943a9a3b8a87585b4a643a5436342604284324351405194b064b0b960ba4032408430b310a3b963a9a3b882a7a895a87580b498b382b34253a5439543a243a043a07285b154b1b351b251b051a6b0ba40 box23860_26_gram129_run0_eq (box23860_26_gram129_run32_eq)

def box23860_26_gram129 : Tree 12 := .close 42 0x643063a943a9a3b8a87585b4a643a5436342604284324351405194b064b0b960ba4032408430b310a3b963a9a3b882a7a895a87580b498b382b34253a5439543a243a043a07285b154b1b351b251b051a6b0ba40
private theorem box23860_26_gram129_checked : box23860_26_gram129.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram128_left = true :=
  Tree.checkToFrom_close_eq box23860_26_gram129_run (by decide +kernel)

private def box23860_26_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram128_right.bind (run row23860Orientation.signs 32 0x643063a943a9a3b8a895a87585b4a643a5436342604284324351405164b0ba4032408430b310a3b963a9a3b882a7a895a87580b498b34253a543954385b154b1b351b051a6b0))).map Grid.toRows)
private def box23860_26_gram130_run0 : Option (Grid 12) := box23860_26_gram130_run0Rows.map Grid.ofRows
private theorem box23860_26_gram130_run0_eq : (box23860_26_gram128_right.bind (run row23860Orientation.signs 32 0x643063a943a9a3b8a895a87585b4a643a5436342604284324351405164b0ba4032408430b310a3b963a9a3b882a7a895a87580b498b34253a543954385b154b1b351b051a6b0)) = box23860_26_gram130_run0 := by decide +kernel

private def box23860_26_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram130_run0.bind (run row23860Orientation.signs 3 0x643063a943a9))).map Grid.toRows)
private def box23860_26_gram130_run32 : Option (Grid 12) := box23860_26_gram130_run32Rows.map Grid.ofRows
private theorem box23860_26_gram130_run32_eq : (box23860_26_gram130_run0.bind (run row23860Orientation.signs 3 0x643063a943a9)) = box23860_26_gram130_run32 := by decide +kernel

private theorem box23860_26_gram130_run : box23860_26_gram128_right.bind (run row23860Orientation.signs 35 0x643063a943a9a3b8a895a87585b4a643a5436342604284324351405164b0ba4032408430b310a3b963a9a3b882a7a895a87580b498b34253a543954385b154b1b351b051a6b0) = box23860_26_gram130_run32 :=
  run_from_eq row23860Orientation.signs 32 3 0x643063a943a9a3b8a895a87585b4a643a5436342604284324351405164b0ba4032408430b310a3b963a9a3b882a7a895a87580b498b34253a543954385b154b1b351b051a6b0 box23860_26_gram130_run0_eq (box23860_26_gram130_run32_eq)

def box23860_26_gram130 : Tree 12 := .close 35 0x643063a943a9a3b8a895a87585b4a643a5436342604284324351405164b0ba4032408430b310a3b963a9a3b882a7a895a87580b498b34253a543954385b154b1b351b051a6b0
private theorem box23860_26_gram130_checked : box23860_26_gram130.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram128_right = true :=
  Tree.checkToFrom_close_eq box23860_26_gram130_run (by decide +kernel)

def box23860_26_gram128 : Tree 12 := .split 87 0xa3b9a3b8a895a875a543a243a043a072ba40a3b9a3b8a895a875a5439543a243a043a072b960ba40a3b9a3b8a895a87598b3a543a243a043604294b064b0b960a3b98153604285b164b0ba40a043a0728153a243843285b1a3b9b960ba4032408153a043a07260428430a39580b482534253a543a2433240a3954253a5439543843285b194b064b0b9603240a395825342538153a543954385b194b08153b3514351b05140519531215095405310 1 11 (95748752092784) box23860_26_gram129 box23860_26_gram130
private theorem box23860_26_gram128_checked : box23860_26_gram128.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram124_right = true :=
  Tree.checkToFrom_split_eq box23860_26_gram128_run box23860_26_gram128_left_eq box23860_26_gram128_right_eq box23860_26_gram129_checked box23860_26_gram130_checked

def box23860_26_gram124 : Tree 12 := .split 13 0xa372703232404051954194b091b0b96061b57385425354b1b051 0 5 (193440001017960) box23860_26_gram125 box23860_26_gram128
theorem box23860_26_gram124_checked : box23860_26_gram124.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram123_left = true :=
  Tree.checkToFrom_split_eq box23860_26_gram124_run box23860_26_gram124_left_eq box23860_26_gram124_right_eq box23860_26_gram125_checked box23860_26_gram128_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
