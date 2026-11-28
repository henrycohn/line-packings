module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram1415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1393_right.bind (run row17503Orientation.signs 8 0x95a150a1a94191a891a451a4a081a031))).map Grid.toRows)
private def box17503_11_gram1415_run0 : Option (Grid 11) := box17503_11_gram1415_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1415_run0_eq : (box17503_11_gram1393_right.bind (run row17503Orientation.signs 8 0x95a150a1a94191a891a451a4a081a031)) = box17503_11_gram1415_run0 := by decide +kernel

private theorem box17503_11_gram1415_run : box17503_11_gram1393_right.bind (run row17503Orientation.signs 8 0x95a150a1a94191a891a451a4a081a031) = box17503_11_gram1415_run0 :=
  box17503_11_gram1415_run0_eq

private def box17503_11_gram1415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1415_run0 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1415_left : Option (Grid 11) := box17503_11_gram1415_leftRows.map Grid.ofRows
private theorem box17503_11_gram1415_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1415_run0 0 0 8 10 (-87089276379344) false = box17503_11_gram1415_left := by decide +kernel

private def box17503_11_gram1415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1415_run0 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1415_right : Option (Grid 11) := box17503_11_gram1415_rightRows.map Grid.ofRows
private theorem box17503_11_gram1415_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1415_run0 0 0 8 10 (-87089276379344) true = box17503_11_gram1415_right := by decide +kernel

private def box17503_11_gram1416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1415_left.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a2519251a2419241652121306120321032a8429682a58295a285605254a192a1a251425150312130321032a86598519882959285619454a1a251215064a995a853a85198a9415031a31053a891a851a886a787a1a381a081))).map Grid.toRows)
private def box17503_11_gram1416_run0 : Option (Grid 11) := box17503_11_gram1416_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1416_run0_eq : (box17503_11_gram1415_left.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a2519251a2419241652121306120321032a8429682a58295a285605254a192a1a251425150312130321032a86598519882959285619454a1a251215064a995a853a85198a9415031a31053a891a851a886a787a1a381a081)) = box17503_11_gram1416_run0 := by decide +kernel

private def box17503_11_gram1416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1416_run0.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a2519251a2419241652121306120321032a8429682a58295a285605254a192a1a251425150312130321032a86598519882959285619454a1a251215064a995a853a85198a9415031))).map Grid.toRows)
private def box17503_11_gram1416_run8 : Option (Grid 11) := box17503_11_gram1416_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1416_run8_eq : (box17503_11_gram1416_run0.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a2519251a2419241652121306120321032a8429682a58295a285605254a192a1a251425150312130321032a86598519882959285619454a1a251215064a995a853a85198a9415031)) = box17503_11_gram1416_run8 := by decide +kernel

private def box17503_11_gram1416_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1416_run8.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a2519251a2419241652121306120321032a8429682a58295a285605254a192a1a251425150312130321032a86598519882959285619454a1))).map Grid.toRows)
private def box17503_11_gram1416_run16 : Option (Grid 11) := box17503_11_gram1416_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1416_run16_eq : (box17503_11_gram1416_run8.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a2519251a2419241652121306120321032a8429682a58295a285605254a192a1a251425150312130321032a86598519882959285619454a1)) = box17503_11_gram1416_run16 := by decide +kernel

private def box17503_11_gram1416_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1416_run16.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a2519251a2419241652121306120321032a8429682a58295a285605254a192a1a251425150312130))).map Grid.toRows)
private def box17503_11_gram1416_run24 : Option (Grid 11) := box17503_11_gram1416_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1416_run24_eq : (box17503_11_gram1416_run16.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a2519251a2419241652121306120321032a8429682a58295a285605254a192a1a251425150312130)) = box17503_11_gram1416_run24 := by decide +kernel

private def box17503_11_gram1416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1416_run24.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a2519251a2419241652121306120321032a8429682a58295))).map Grid.toRows)
private def box17503_11_gram1416_run32 : Option (Grid 11) := box17503_11_gram1416_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1416_run32_eq : (box17503_11_gram1416_run24.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a2519251a2419241652121306120321032a8429682a58295)) = box17503_11_gram1416_run32 := by decide +kernel

private def box17503_11_gram1416_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1416_run32.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a2519251a2419241))).map Grid.toRows)
private def box17503_11_gram1416_run40 : Option (Grid 11) := box17503_11_gram1416_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1416_run40_eq : (box17503_11_gram1416_run32.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a2519251a2419241)) = box17503_11_gram1416_run40 := by decide +kernel

private def box17503_11_gram1416_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1416_run40.bind (run row17503Orientation.signs 1 0x9642))).map Grid.toRows)
private def box17503_11_gram1416_run48 : Option (Grid 11) := box17503_11_gram1416_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1416_run48_eq : (box17503_11_gram1416_run40.bind (run row17503Orientation.signs 1 0x9642)) = box17503_11_gram1416_run48 := by decide +kernel

private theorem box17503_11_gram1416_run : box17503_11_gram1415_left.bind (run row17503Orientation.signs 49 0x964292a142a1a2916451a2519251a2419241652121306120321032a8429682a58295a285605254a192a1a251425150312130321032a86598519882959285619454a1a251215064a995a853a85198a9415031a31053a891a851a886a787a1a381a081) = box17503_11_gram1416_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x964292a142a1a2916451a2519251a2419241652121306120321032a8429682a58295a285605254a192a1a251425150312130321032a86598519882959285619454a1a251215064a995a853a85198a9415031a31053a891a851a886a787a1a381a081 box17503_11_gram1416_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x964292a142a1a2916451a2519251a2419241652121306120321032a8429682a58295a285605254a192a1a251425150312130321032a86598519882959285619454a1a251215064a995a853a85198a9415031 box17503_11_gram1416_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x964292a142a1a2916451a2519251a2419241652121306120321032a8429682a58295a285605254a192a1a251425150312130321032a86598519882959285619454a1 box17503_11_gram1416_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x964292a142a1a2916451a2519251a2419241652121306120321032a8429682a58295a285605254a192a1a251425150312130 box17503_11_gram1416_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x964292a142a1a2916451a2519251a2419241652121306120321032a8429682a58295 box17503_11_gram1416_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x964292a142a1a2916451a2519251a2419241 box17503_11_gram1416_run40_eq (box17503_11_gram1416_run48_eq))))))

def box17503_11_gram1416 : Tree 11 := .close 49 0x964292a142a1a2916451a2519251a2419241652121306120321032a8429682a58295a285605254a192a1a251425150312130321032a86598519882959285619454a1a251215064a995a853a85198a9415031a31053a891a851a886a787a1a381a081
private theorem box17503_11_gram1416_checked : box17503_11_gram1416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1415_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1416_run (by decide +kernel)

private def box17503_11_gram1417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1415_right.bind (run row17503Orientation.signs 3 0xa25195a891a8))).map Grid.toRows)
private def box17503_11_gram1417_run0 : Option (Grid 11) := box17503_11_gram1417_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1417_run0_eq : (box17503_11_gram1415_right.bind (run row17503Orientation.signs 3 0xa25195a891a8)) = box17503_11_gram1417_run0 := by decide +kernel

private theorem box17503_11_gram1417_run : box17503_11_gram1415_right.bind (run row17503Orientation.signs 3 0xa25195a891a8) = box17503_11_gram1417_run0 :=
  box17503_11_gram1417_run0_eq

private def box17503_11_gram1417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1417_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1417_left : Option (Grid 11) := box17503_11_gram1417_leftRows.map Grid.ofRows
private theorem box17503_11_gram1417_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1417_run0 0 0 1 8 (187267179800668) false = box17503_11_gram1417_left := by decide +kernel

private def box17503_11_gram1417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1417_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1417_right : Option (Grid 11) := box17503_11_gram1417_rightRows.map Grid.ofRows
private theorem box17503_11_gram1417_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1417_run0 0 0 1 8 (187267179800668) true = box17503_11_gram1417_right := by decide +kernel

private def box17503_11_gram1418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1417_left.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a251215051a850a8a0818031))).map Grid.toRows)
private def box17503_11_gram1418_run0 : Option (Grid 11) := box17503_11_gram1418_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1418_run0_eq : (box17503_11_gram1417_left.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a251215051a850a8a0818031)) = box17503_11_gram1418_run0 := by decide +kernel

private def box17503_11_gram1418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1418_run0.bind (run row17503Orientation.signs 3 0x829592a1a285))).map Grid.toRows)
private def box17503_11_gram1418_run8 : Option (Grid 11) := box17503_11_gram1418_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1418_run8_eq : (box17503_11_gram1418_run0.bind (run row17503Orientation.signs 3 0x829592a1a285)) = box17503_11_gram1418_run8 := by decide +kernel

private theorem box17503_11_gram1418_run : box17503_11_gram1417_left.bind (run row17503Orientation.signs 11 0x829592a1a285829592a1a251215051a850a8a0818031) = box17503_11_gram1418_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x829592a1a285829592a1a251215051a850a8a0818031 box17503_11_gram1418_run0_eq (box17503_11_gram1418_run8_eq)

private def box17503_11_gram1418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1418_run8 0 0 1 10 (143232695550819) false).map Grid.toRows)
private def box17503_11_gram1418_left : Option (Grid 11) := box17503_11_gram1418_leftRows.map Grid.ofRows
private theorem box17503_11_gram1418_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1418_run8 0 0 1 10 (143232695550819) false = box17503_11_gram1418_left := by decide +kernel

private def box17503_11_gram1418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1418_run8 0 0 1 10 (143232695550819) true).map Grid.toRows)
private def box17503_11_gram1418_right : Option (Grid 11) := box17503_11_gram1418_rightRows.map Grid.ofRows
private theorem box17503_11_gram1418_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1418_run8 0 0 1 10 (143232695550819) true = box17503_11_gram1418_right := by decide +kernel

private def box17503_11_gram1419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1418_left.bind (run row17503Orientation.signs 8 0x312032a8217682a5619461526451a2517251652121306120321032a8659882a58295a285605292a18671a2512130321032a8659882a58295a2856194504375a154a192a14351a251215064a995a853a851a850a886a78295a285718387a154a192a140a1a381a251a941a031))).map Grid.toRows)
private def box17503_11_gram1419_run0 : Option (Grid 11) := box17503_11_gram1419_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1419_run0_eq : (box17503_11_gram1418_left.bind (run row17503Orientation.signs 8 0x312032a8217682a5619461526451a2517251652121306120321032a8659882a58295a285605292a18671a2512130321032a8659882a58295a2856194504375a154a192a14351a251215064a995a853a851a850a886a78295a285718387a154a192a140a1a381a251a941a031)) = box17503_11_gram1419_run0 := by decide +kernel

private def box17503_11_gram1419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1419_run0.bind (run row17503Orientation.signs 8 0x312032a8217682a5619461526451a2517251652121306120321032a8659882a58295a285605292a18671a2512130321032a8659882a58295a2856194504375a154a192a14351a251215064a995a853a851a850a886a78295a2857183))).map Grid.toRows)
private def box17503_11_gram1419_run8 : Option (Grid 11) := box17503_11_gram1419_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1419_run8_eq : (box17503_11_gram1419_run0.bind (run row17503Orientation.signs 8 0x312032a8217682a5619461526451a2517251652121306120321032a8659882a58295a285605292a18671a2512130321032a8659882a58295a2856194504375a154a192a14351a251215064a995a853a851a850a886a78295a2857183)) = box17503_11_gram1419_run8 := by decide +kernel

private def box17503_11_gram1419_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1419_run8.bind (run row17503Orientation.signs 8 0x312032a8217682a5619461526451a2517251652121306120321032a8659882a58295a285605292a18671a2512130321032a8659882a58295a2856194504375a154a192a14351a251215064a9))).map Grid.toRows)
private def box17503_11_gram1419_run16 : Option (Grid 11) := box17503_11_gram1419_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1419_run16_eq : (box17503_11_gram1419_run8.bind (run row17503Orientation.signs 8 0x312032a8217682a5619461526451a2517251652121306120321032a8659882a58295a285605292a18671a2512130321032a8659882a58295a2856194504375a154a192a14351a251215064a9)) = box17503_11_gram1419_run16 := by decide +kernel

private def box17503_11_gram1419_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1419_run16.bind (run row17503Orientation.signs 8 0x312032a8217682a5619461526451a2517251652121306120321032a8659882a58295a285605292a18671a2512130321032a8659882a58295a2856194))).map Grid.toRows)
private def box17503_11_gram1419_run24 : Option (Grid 11) := box17503_11_gram1419_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1419_run24_eq : (box17503_11_gram1419_run16.bind (run row17503Orientation.signs 8 0x312032a8217682a5619461526451a2517251652121306120321032a8659882a58295a285605292a18671a2512130321032a8659882a58295a2856194)) = box17503_11_gram1419_run24 := by decide +kernel

private def box17503_11_gram1419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1419_run24.bind (run row17503Orientation.signs 8 0x312032a8217682a5619461526451a2517251652121306120321032a8659882a58295a285605292a18671a251))).map Grid.toRows)
private def box17503_11_gram1419_run32 : Option (Grid 11) := box17503_11_gram1419_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1419_run32_eq : (box17503_11_gram1419_run24.bind (run row17503Orientation.signs 8 0x312032a8217682a5619461526451a2517251652121306120321032a8659882a58295a285605292a18671a251)) = box17503_11_gram1419_run32 := by decide +kernel

private def box17503_11_gram1419_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1419_run32.bind (run row17503Orientation.signs 8 0x312032a8217682a5619461526451a2517251652121306120321032a8))).map Grid.toRows)
private def box17503_11_gram1419_run40 : Option (Grid 11) := box17503_11_gram1419_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1419_run40_eq : (box17503_11_gram1419_run32.bind (run row17503Orientation.signs 8 0x312032a8217682a5619461526451a2517251652121306120321032a8)) = box17503_11_gram1419_run40 := by decide +kernel

private def box17503_11_gram1419_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1419_run40.bind (run row17503Orientation.signs 6 0x312032a8217682a561946152))).map Grid.toRows)
private def box17503_11_gram1419_run48 : Option (Grid 11) := box17503_11_gram1419_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1419_run48_eq : (box17503_11_gram1419_run40.bind (run row17503Orientation.signs 6 0x312032a8217682a561946152)) = box17503_11_gram1419_run48 := by decide +kernel

private theorem box17503_11_gram1419_run : box17503_11_gram1418_left.bind (run row17503Orientation.signs 54 0x312032a8217682a5619461526451a2517251652121306120321032a8659882a58295a285605292a18671a2512130321032a8659882a58295a2856194504375a154a192a14351a251215064a995a853a851a850a886a78295a285718387a154a192a140a1a381a251a941a031) = box17503_11_gram1419_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x312032a8217682a5619461526451a2517251652121306120321032a8659882a58295a285605292a18671a2512130321032a8659882a58295a2856194504375a154a192a14351a251215064a995a853a851a850a886a78295a285718387a154a192a140a1a381a251a941a031 box17503_11_gram1419_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x312032a8217682a5619461526451a2517251652121306120321032a8659882a58295a285605292a18671a2512130321032a8659882a58295a2856194504375a154a192a14351a251215064a995a853a851a850a886a78295a2857183 box17503_11_gram1419_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x312032a8217682a5619461526451a2517251652121306120321032a8659882a58295a285605292a18671a2512130321032a8659882a58295a2856194504375a154a192a14351a251215064a9 box17503_11_gram1419_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x312032a8217682a5619461526451a2517251652121306120321032a8659882a58295a285605292a18671a2512130321032a8659882a58295a2856194 box17503_11_gram1419_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x312032a8217682a5619461526451a2517251652121306120321032a8659882a58295a285605292a18671a251 box17503_11_gram1419_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a8217682a5619461526451a2517251652121306120321032a8 box17503_11_gram1419_run40_eq (box17503_11_gram1419_run48_eq))))))

def box17503_11_gram1419 : Tree 11 := .close 54 0x312032a8217682a5619461526451a2517251652121306120321032a8659882a58295a285605292a18671a2512130321032a8659882a58295a2856194504375a154a192a14351a251215064a995a853a851a850a886a78295a285718387a154a192a140a1a381a251a941a031
private theorem box17503_11_gram1419_checked : box17503_11_gram1419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1418_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1419_run (by decide +kernel)

private def box17503_11_gram1420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1418_right.bind (run row17503Orientation.signs 8 0x60944093645360929052605292a19081a251652150212130321095a893a832a8659886a7a69782a5829591a4619492a3504354a14351a251a9419031215064a997a895a893a853a891a861a851a850a851a487a154a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_11_gram1420_run0 : Option (Grid 11) := box17503_11_gram1420_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1420_run0_eq : (box17503_11_gram1418_right.bind (run row17503Orientation.signs 8 0x60944093645360929052605292a19081a251652150212130321095a893a832a8659886a7a69782a5829591a4619492a3504354a14351a251a9419031215064a997a895a893a853a891a861a851a850a851a487a154a140a1a381a081a941a031)) = box17503_11_gram1420_run0 := by decide +kernel

private def box17503_11_gram1420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1420_run0.bind (run row17503Orientation.signs 8 0x60944093645360929052605292a19081a251652150212130321095a893a832a8659886a7a69782a5829591a4619492a3504354a14351a251a9419031215064a997a895a893a853a891a861a851a850a8))).map Grid.toRows)
private def box17503_11_gram1420_run8 : Option (Grid 11) := box17503_11_gram1420_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1420_run8_eq : (box17503_11_gram1420_run0.bind (run row17503Orientation.signs 8 0x60944093645360929052605292a19081a251652150212130321095a893a832a8659886a7a69782a5829591a4619492a3504354a14351a251a9419031215064a997a895a893a853a891a861a851a850a8)) = box17503_11_gram1420_run8 := by decide +kernel

private def box17503_11_gram1420_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1420_run8.bind (run row17503Orientation.signs 8 0x60944093645360929052605292a19081a251652150212130321095a893a832a8659886a7a69782a5829591a4619492a3504354a14351a251a9419031215064a9))).map Grid.toRows)
private def box17503_11_gram1420_run16 : Option (Grid 11) := box17503_11_gram1420_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1420_run16_eq : (box17503_11_gram1420_run8.bind (run row17503Orientation.signs 8 0x60944093645360929052605292a19081a251652150212130321095a893a832a8659886a7a69782a5829591a4619492a3504354a14351a251a9419031215064a9)) = box17503_11_gram1420_run16 := by decide +kernel

private def box17503_11_gram1420_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1420_run16.bind (run row17503Orientation.signs 8 0x60944093645360929052605292a19081a251652150212130321095a893a832a8659886a7a69782a5829591a4619492a3))).map Grid.toRows)
private def box17503_11_gram1420_run24 : Option (Grid 11) := box17503_11_gram1420_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1420_run24_eq : (box17503_11_gram1420_run16.bind (run row17503Orientation.signs 8 0x60944093645360929052605292a19081a251652150212130321095a893a832a8659886a7a69782a5829591a4619492a3)) = box17503_11_gram1420_run24 := by decide +kernel

private def box17503_11_gram1420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1420_run24.bind (run row17503Orientation.signs 8 0x60944093645360929052605292a19081a251652150212130321095a893a832a8))).map Grid.toRows)
private def box17503_11_gram1420_run32 : Option (Grid 11) := box17503_11_gram1420_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1420_run32_eq : (box17503_11_gram1420_run24.bind (run row17503Orientation.signs 8 0x60944093645360929052605292a19081a251652150212130321095a893a832a8)) = box17503_11_gram1420_run32 := by decide +kernel

private def box17503_11_gram1420_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1420_run32.bind (run row17503Orientation.signs 8 0x60944093645360929052605292a19081))).map Grid.toRows)
private def box17503_11_gram1420_run40 : Option (Grid 11) := box17503_11_gram1420_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1420_run40_eq : (box17503_11_gram1420_run32.bind (run row17503Orientation.signs 8 0x60944093645360929052605292a19081)) = box17503_11_gram1420_run40 := by decide +kernel

private theorem box17503_11_gram1420_run : box17503_11_gram1418_right.bind (run row17503Orientation.signs 48 0x60944093645360929052605292a19081a251652150212130321095a893a832a8659886a7a69782a5829591a4619492a3504354a14351a251a9419031215064a997a895a893a853a891a861a851a850a851a487a154a140a1a381a081a941a031) = box17503_11_gram1420_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x60944093645360929052605292a19081a251652150212130321095a893a832a8659886a7a69782a5829591a4619492a3504354a14351a251a9419031215064a997a895a893a853a891a861a851a850a851a487a154a140a1a381a081a941a031 box17503_11_gram1420_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x60944093645360929052605292a19081a251652150212130321095a893a832a8659886a7a69782a5829591a4619492a3504354a14351a251a9419031215064a997a895a893a853a891a861a851a850a8 box17503_11_gram1420_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x60944093645360929052605292a19081a251652150212130321095a893a832a8659886a7a69782a5829591a4619492a3504354a14351a251a9419031215064a9 box17503_11_gram1420_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x60944093645360929052605292a19081a251652150212130321095a893a832a8659886a7a69782a5829591a4619492a3 box17503_11_gram1420_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x60944093645360929052605292a19081a251652150212130321095a893a832a8 box17503_11_gram1420_run32_eq (box17503_11_gram1420_run40_eq)))))

def box17503_11_gram1420 : Tree 11 := .close 48 0x60944093645360929052605292a19081a251652150212130321095a893a832a8659886a7a69782a5829591a4619492a3504354a14351a251a9419031215064a997a895a893a853a891a861a851a850a851a487a154a140a1a381a081a941a031
private theorem box17503_11_gram1420_checked : box17503_11_gram1420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1418_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1420_run (by decide +kernel)

def box17503_11_gram1418 : Tree 11 := .split 11 0x829592a1a285829592a1a251215051a850a8a0818031 1 10 (143232695550819) box17503_11_gram1419 box17503_11_gram1420
private theorem box17503_11_gram1418_checked : box17503_11_gram1418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1417_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1418_run box17503_11_gram1418_left_eq box17503_11_gram1418_right_eq box17503_11_gram1419_checked box17503_11_gram1420_checked

private def box17503_11_gram1421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1417_right.bind (run row17503Orientation.signs 8 0x8064865454a3409360929052605292a14351a25190316521502164802130321086a995a832a8659886a7a69782a56194605297a154a19381a251a941503121a0a21064a995a853a891a861a851a887a184a140a1a981a381a08184318031))).map Grid.toRows)
private def box17503_11_gram1421_run0 : Option (Grid 11) := box17503_11_gram1421_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1421_run0_eq : (box17503_11_gram1417_right.bind (run row17503Orientation.signs 8 0x8064865454a3409360929052605292a14351a25190316521502164802130321086a995a832a8659886a7a69782a56194605297a154a19381a251a941503121a0a21064a995a853a891a861a851a887a184a140a1a981a381a08184318031)) = box17503_11_gram1421_run0 := by decide +kernel

private def box17503_11_gram1421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1421_run0.bind (run row17503Orientation.signs 8 0x8064865454a3409360929052605292a14351a25190316521502164802130321086a995a832a8659886a7a69782a56194605297a154a19381a251a941503121a0a21064a995a853a891a861a851a8))).map Grid.toRows)
private def box17503_11_gram1421_run8 : Option (Grid 11) := box17503_11_gram1421_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1421_run8_eq : (box17503_11_gram1421_run0.bind (run row17503Orientation.signs 8 0x8064865454a3409360929052605292a14351a25190316521502164802130321086a995a832a8659886a7a69782a56194605297a154a19381a251a941503121a0a21064a995a853a891a861a851a8)) = box17503_11_gram1421_run8 := by decide +kernel

private def box17503_11_gram1421_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1421_run8.bind (run row17503Orientation.signs 8 0x8064865454a3409360929052605292a14351a25190316521502164802130321086a995a832a8659886a7a69782a56194605297a154a19381a251a9415031))).map Grid.toRows)
private def box17503_11_gram1421_run16 : Option (Grid 11) := box17503_11_gram1421_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1421_run16_eq : (box17503_11_gram1421_run8.bind (run row17503Orientation.signs 8 0x8064865454a3409360929052605292a14351a25190316521502164802130321086a995a832a8659886a7a69782a56194605297a154a19381a251a9415031)) = box17503_11_gram1421_run16 := by decide +kernel

private def box17503_11_gram1421_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1421_run16.bind (run row17503Orientation.signs 8 0x8064865454a3409360929052605292a14351a25190316521502164802130321086a995a832a8659886a7a69782a5))).map Grid.toRows)
private def box17503_11_gram1421_run24 : Option (Grid 11) := box17503_11_gram1421_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1421_run24_eq : (box17503_11_gram1421_run16.bind (run row17503Orientation.signs 8 0x8064865454a3409360929052605292a14351a25190316521502164802130321086a995a832a8659886a7a69782a5)) = box17503_11_gram1421_run24 := by decide +kernel

private def box17503_11_gram1421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1421_run24.bind (run row17503Orientation.signs 8 0x8064865454a3409360929052605292a14351a25190316521502164802130))).map Grid.toRows)
private def box17503_11_gram1421_run32 : Option (Grid 11) := box17503_11_gram1421_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1421_run32_eq : (box17503_11_gram1421_run24.bind (run row17503Orientation.signs 8 0x8064865454a3409360929052605292a14351a25190316521502164802130)) = box17503_11_gram1421_run32 := by decide +kernel

private def box17503_11_gram1421_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1421_run32.bind (run row17503Orientation.signs 7 0x8064865454a34093609290526052))).map Grid.toRows)
private def box17503_11_gram1421_run40 : Option (Grid 11) := box17503_11_gram1421_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1421_run40_eq : (box17503_11_gram1421_run32.bind (run row17503Orientation.signs 7 0x8064865454a34093609290526052)) = box17503_11_gram1421_run40 := by decide +kernel

private theorem box17503_11_gram1421_run : box17503_11_gram1417_right.bind (run row17503Orientation.signs 47 0x8064865454a3409360929052605292a14351a25190316521502164802130321086a995a832a8659886a7a69782a56194605297a154a19381a251a941503121a0a21064a995a853a891a861a851a887a184a140a1a981a381a08184318031) = box17503_11_gram1421_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x8064865454a3409360929052605292a14351a25190316521502164802130321086a995a832a8659886a7a69782a56194605297a154a19381a251a941503121a0a21064a995a853a891a861a851a887a184a140a1a981a381a08184318031 box17503_11_gram1421_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x8064865454a3409360929052605292a14351a25190316521502164802130321086a995a832a8659886a7a69782a56194605297a154a19381a251a941503121a0a21064a995a853a891a861a851a8 box17503_11_gram1421_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x8064865454a3409360929052605292a14351a25190316521502164802130321086a995a832a8659886a7a69782a56194605297a154a19381a251a9415031 box17503_11_gram1421_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x8064865454a3409360929052605292a14351a25190316521502164802130321086a995a832a8659886a7a69782a5 box17503_11_gram1421_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x8064865454a3409360929052605292a14351a25190316521502164802130 box17503_11_gram1421_run32_eq (box17503_11_gram1421_run40_eq)))))

def box17503_11_gram1421 : Tree 11 := .close 47 0x8064865454a3409360929052605292a14351a25190316521502164802130321086a995a832a8659886a7a69782a56194605297a154a19381a251a941503121a0a21064a995a853a891a861a851a887a184a140a1a981a381a08184318031
private theorem box17503_11_gram1421_checked : box17503_11_gram1421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1417_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1421_run (by decide +kernel)

def box17503_11_gram1417 : Tree 11 := .split 3 0xa25195a891a8 1 8 (187267179800668) box17503_11_gram1418 box17503_11_gram1421
private theorem box17503_11_gram1417_checked : box17503_11_gram1417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1415_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1417_run box17503_11_gram1417_left_eq box17503_11_gram1417_right_eq box17503_11_gram1418_checked box17503_11_gram1421_checked

def box17503_11_gram1415 : Tree 11 := .split 8 0x95a150a1a94191a891a451a4a081a031 8 10 (-87089276379344) box17503_11_gram1416 box17503_11_gram1417
theorem box17503_11_gram1415_checked : box17503_11_gram1415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1393_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1415_run box17503_11_gram1415_left_eq box17503_11_gram1415_right_eq box17503_11_gram1416_checked box17503_11_gram1417_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
