module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.Bounds

/-! # Gram checks for row 27029 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27029_15_gram93_run : box27029_15_gram83_right.bind (run row27029Orientation.signs 0 0x0) = box27029_15_gram83_right :=
  run_from_zero row27029Orientation.signs 0 box27029_15_gram83_right

private def box27029_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram83_right 0 0 1 11 (149579091113563) false).map Grid.toRows)
private def box27029_15_gram93_left : Option (Grid 12) := box27029_15_gram93_leftRows.map Grid.ofRows
private theorem box27029_15_gram93_left_eq : splitChild? row27029Orientation.signs box27029_15_gram83_right 0 0 1 11 (149579091113563) false = box27029_15_gram93_left := by decide +kernel

private def box27029_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram83_right 0 0 1 11 (149579091113563) true).map Grid.toRows)
private def box27029_15_gram93_right : Option (Grid 12) := box27029_15_gram93_rightRows.map Grid.ofRows
private theorem box27029_15_gram93_right_eq : splitChild? row27029Orientation.signs box27029_15_gram83_right 0 0 1 11 (149579091113563) true = box27029_15_gram93_right := by decide +kernel

private def box27029_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram93_left.bind (run row27029Orientation.signs 6 0xb05350b1b451a051b043b431))).map Grid.toRows)
private def box27029_15_gram94_run0 : Option (Grid 12) := box27029_15_gram94_run0Rows.map Grid.ofRows
private theorem box27029_15_gram94_run0_eq : (box27029_15_gram93_left.bind (run row27029Orientation.signs 6 0xb05350b1b451a051b043b431)) = box27029_15_gram94_run0 := by decide +kernel

private theorem box27029_15_gram94_run : box27029_15_gram93_left.bind (run row27029Orientation.signs 6 0xb05350b1b451a051b043b431) = box27029_15_gram94_run0 :=
  box27029_15_gram94_run0_eq

private def box27029_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram94_run0 0 0 3 11 (-40681649581794) false).map Grid.toRows)
private def box27029_15_gram94_left : Option (Grid 12) := box27029_15_gram94_leftRows.map Grid.ofRows
private theorem box27029_15_gram94_left_eq : splitChild? row27029Orientation.signs box27029_15_gram94_run0 0 0 3 11 (-40681649581794) false = box27029_15_gram94_left := by decide +kernel

private def box27029_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram94_run0 0 0 3 11 (-40681649581794) true).map Grid.toRows)
private def box27029_15_gram94_right : Option (Grid 12) := box27029_15_gram94_rightRows.map Grid.ofRows
private theorem box27029_15_gram94_right_eq : splitChild? row27029Orientation.signs box27029_15_gram94_run0 0 0 3 11 (-40681649581794) true = box27029_15_gram94_right := by decide +kernel

private def box27029_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram94_left.bind (run row27029Orientation.signs 6 0xb45154104210a3b850b1b031))).map Grid.toRows)
private def box27029_15_gram95_run0 : Option (Grid 12) := box27029_15_gram95_run0Rows.map Grid.ofRows
private theorem box27029_15_gram95_run0_eq : (box27029_15_gram94_left.bind (run row27029Orientation.signs 6 0xb45154104210a3b850b1b031)) = box27029_15_gram95_run0 := by decide +kernel

private theorem box27029_15_gram95_run : box27029_15_gram94_left.bind (run row27029Orientation.signs 6 0xb45154104210a3b850b1b031) = box27029_15_gram95_run0 :=
  box27029_15_gram95_run0_eq

private def box27029_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram95_run0 0 0 1 11 (139559130024250) false).map Grid.toRows)
private def box27029_15_gram95_left : Option (Grid 12) := box27029_15_gram95_leftRows.map Grid.ofRows
private theorem box27029_15_gram95_left_eq : splitChild? row27029Orientation.signs box27029_15_gram95_run0 0 0 1 11 (139559130024250) false = box27029_15_gram95_left := by decide +kernel

private def box27029_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram95_run0 0 0 1 11 (139559130024250) true).map Grid.toRows)
private def box27029_15_gram95_right : Option (Grid 12) := box27029_15_gram95_rightRows.map Grid.ofRows
private theorem box27029_15_gram95_right_eq : splitChild? row27029Orientation.signs box27029_15_gram95_run0 0 0 1 11 (139559130024250) true = box27029_15_gram95_right := by decide +kernel

private def box27029_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram95_left.bind (run row27029Orientation.signs 11 0x86718143804376b13250a4b865a784b350b1b431b031))).map Grid.toRows)
private def box27029_15_gram96_run0 : Option (Grid 12) := box27029_15_gram96_run0Rows.map Grid.ofRows
private theorem box27029_15_gram96_run0_eq : (box27029_15_gram95_left.bind (run row27029Orientation.signs 11 0x86718143804376b13250a4b865a784b350b1b431b031)) = box27029_15_gram96_run0 := by decide +kernel

private theorem box27029_15_gram96_run : box27029_15_gram95_left.bind (run row27029Orientation.signs 11 0x86718143804376b13250a4b865a784b350b1b431b031) = box27029_15_gram96_run0 :=
  box27029_15_gram96_run0_eq

private def box27029_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram96_run0 0 0 3 11 (-46084288395890) false).map Grid.toRows)
private def box27029_15_gram96_left : Option (Grid 12) := box27029_15_gram96_leftRows.map Grid.ofRows
private theorem box27029_15_gram96_left_eq : splitChild? row27029Orientation.signs box27029_15_gram96_run0 0 0 3 11 (-46084288395890) false = box27029_15_gram96_left := by decide +kernel

private def box27029_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram96_run0 0 0 3 11 (-46084288395890) true).map Grid.toRows)
private def box27029_15_gram96_right : Option (Grid 12) := box27029_15_gram96_rightRows.map Grid.ofRows
private theorem box27029_15_gram96_right_eq : splitChild? row27029Orientation.signs box27029_15_gram96_run0 0 0 3 11 (-46084288395890) true = box27029_15_gram96_right := by decide +kernel

private def box27029_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram96_left.bind (run row27029Orientation.signs 32 0x542052a742b6a2b3b263b2535341504142b054a064a932a8a3b463b4a0b4a6b3a4b3a072b28182717041218074ba64a9a3b8ba75a3b4a6b3a4b3b783a2536372a3b873b863b871b573a5ba75a382a37276b1b78174818271b72161b02180325074a582b3b253a2538143804350b13250a4b873b8a3b5a3b484b354b3b04354b153b150b1b431b031))).map Grid.toRows)
private def box27029_15_gram97_run0 : Option (Grid 12) := box27029_15_gram97_run0Rows.map Grid.ofRows
private theorem box27029_15_gram97_run0_eq : (box27029_15_gram96_left.bind (run row27029Orientation.signs 32 0x542052a742b6a2b3b263b2535341504142b054a064a932a8a3b463b4a0b4a6b3a4b3a072b28182717041218074ba64a9a3b8ba75a3b4a6b3a4b3b783a2536372a3b873b863b871b573a5ba75a382a37276b1b78174818271b72161b02180325074a582b3b253a2538143804350b13250a4b873b8a3b5a3b484b354b3b04354b153b150b1b431b031)) = box27029_15_gram97_run0 := by decide +kernel

private def box27029_15_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram97_run0.bind (run row27029Orientation.signs 32 0x542052a742b6a2b3b263b2535341504142b054a064a932a8a3b463b4a0b4a6b3a4b3a072b28182717041218074ba64a9a3b8ba75a3b4a6b3a4b3b783a2536372a3b873b863b871b5))).map Grid.toRows)
private def box27029_15_gram97_run32 : Option (Grid 12) := box27029_15_gram97_run32Rows.map Grid.ofRows
private theorem box27029_15_gram97_run32_eq : (box27029_15_gram97_run0.bind (run row27029Orientation.signs 32 0x542052a742b6a2b3b263b2535341504142b054a064a932a8a3b463b4a0b4a6b3a4b3a072b28182717041218074ba64a9a3b8ba75a3b4a6b3a4b3b783a2536372a3b873b863b871b5)) = box27029_15_gram97_run32 := by decide +kernel

private def box27029_15_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram97_run32.bind (run row27029Orientation.signs 4 0x542052a742b6a2b3))).map Grid.toRows)
private def box27029_15_gram97_run64 : Option (Grid 12) := box27029_15_gram97_run64Rows.map Grid.ofRows
private theorem box27029_15_gram97_run64_eq : (box27029_15_gram97_run32.bind (run row27029Orientation.signs 4 0x542052a742b6a2b3)) = box27029_15_gram97_run64 := by decide +kernel

private theorem box27029_15_gram97_run : box27029_15_gram96_left.bind (run row27029Orientation.signs 68 0x542052a742b6a2b3b263b2535341504142b054a064a932a8a3b463b4a0b4a6b3a4b3a072b28182717041218074ba64a9a3b8ba75a3b4a6b3a4b3b783a2536372a3b873b863b871b573a5ba75a382a37276b1b78174818271b72161b02180325074a582b3b253a2538143804350b13250a4b873b8a3b5a3b484b354b3b04354b153b150b1b431b031) = box27029_15_gram97_run64 :=
  run_from_eq row27029Orientation.signs 32 36 0x542052a742b6a2b3b263b2535341504142b054a064a932a8a3b463b4a0b4a6b3a4b3a072b28182717041218074ba64a9a3b8ba75a3b4a6b3a4b3b783a2536372a3b873b863b871b573a5ba75a382a37276b1b78174818271b72161b02180325074a582b3b253a2538143804350b13250a4b873b8a3b5a3b484b354b3b04354b153b150b1b431b031 box27029_15_gram97_run0_eq (run_from_eq row27029Orientation.signs 32 4 0x542052a742b6a2b3b263b2535341504142b054a064a932a8a3b463b4a0b4a6b3a4b3a072b28182717041218074ba64a9a3b8ba75a3b4a6b3a4b3b783a2536372a3b873b863b871b5 box27029_15_gram97_run32_eq (box27029_15_gram97_run64_eq))

def box27029_15_gram97 : Tree 12 := .close 68 0x542052a742b6a2b3b263b2535341504142b054a064a932a8a3b463b4a0b4a6b3a4b3a072b28182717041218074ba64a9a3b8ba75a3b4a6b3a4b3b783a2536372a3b873b863b871b573a5ba75a382a37276b1b78174818271b72161b02180325074a582b3b253a2538143804350b13250a4b873b8a3b5a3b484b354b3b04354b153b150b1b431b031
private theorem box27029_15_gram97_checked : box27029_15_gram97.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram96_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram97_run (by decide +kernel)

private def box27029_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram96_right.bind (run row27029Orientation.signs 32 0x542052a742b6a2b3b281b2514231218064a9ba75a3b4a6b3a4b3a382a3b1b781827121806350ba7565b381b3814380436372a17250b18271b7212180325063b873b5a3b484b354b382b380b3b253a253b04353b160b150b1b431b031))).map Grid.toRows)
private def box27029_15_gram98_run0 : Option (Grid 12) := box27029_15_gram98_run0Rows.map Grid.ofRows
private theorem box27029_15_gram98_run0_eq : (box27029_15_gram96_right.bind (run row27029Orientation.signs 32 0x542052a742b6a2b3b281b2514231218064a9ba75a3b4a6b3a4b3a382a3b1b781827121806350ba7565b381b3814380436372a17250b18271b7212180325063b873b5a3b484b354b382b380b3b253a253b04353b160b150b1b431b031)) = box27029_15_gram98_run0 := by decide +kernel

private def box27029_15_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram98_run0.bind (run row27029Orientation.signs 14 0x542052a742b6a2b3b281b2514231218064a9ba75a3b4a6b3a4b3a382))).map Grid.toRows)
private def box27029_15_gram98_run32 : Option (Grid 12) := box27029_15_gram98_run32Rows.map Grid.ofRows
private theorem box27029_15_gram98_run32_eq : (box27029_15_gram98_run0.bind (run row27029Orientation.signs 14 0x542052a742b6a2b3b281b2514231218064a9ba75a3b4a6b3a4b3a382)) = box27029_15_gram98_run32 := by decide +kernel

private theorem box27029_15_gram98_run : box27029_15_gram96_right.bind (run row27029Orientation.signs 46 0x542052a742b6a2b3b281b2514231218064a9ba75a3b4a6b3a4b3a382a3b1b781827121806350ba7565b381b3814380436372a17250b18271b7212180325063b873b5a3b484b354b382b380b3b253a253b04353b160b150b1b431b031) = box27029_15_gram98_run32 :=
  run_from_eq row27029Orientation.signs 32 14 0x542052a742b6a2b3b281b2514231218064a9ba75a3b4a6b3a4b3a382a3b1b781827121806350ba7565b381b3814380436372a17250b18271b7212180325063b873b5a3b484b354b382b380b3b253a253b04353b160b150b1b431b031 box27029_15_gram98_run0_eq (box27029_15_gram98_run32_eq)

def box27029_15_gram98 : Tree 12 := .close 46 0x542052a742b6a2b3b281b2514231218064a9ba75a3b4a6b3a4b3a382a3b1b781827121806350ba7565b381b3814380436372a17250b18271b7212180325063b873b5a3b484b354b382b380b3b253a253b04353b160b150b1b431b031
private theorem box27029_15_gram98_checked : box27029_15_gram98.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram96_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram98_run (by decide +kernel)

def box27029_15_gram96 : Tree 12 := .split 11 0x86718143804376b13250a4b865a784b350b1b431b031 3 11 (-46084288395890) box27029_15_gram97 box27029_15_gram98
private theorem box27029_15_gram96_checked : box27029_15_gram96.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram95_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram96_run box27029_15_gram96_left_eq box27029_15_gram96_right_eq box27029_15_gram97_checked box27029_15_gram98_checked

private def box27029_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram95_right.bind (run row27029Orientation.signs 20 0xb451a287a17582b380437031325073b873b571b570b584b354b3b04350b1b781b451b051b431b031))).map Grid.toRows)
private def box27029_15_gram99_run0 : Option (Grid 12) := box27029_15_gram99_run0Rows.map Grid.ofRows
private theorem box27029_15_gram99_run0_eq : (box27029_15_gram95_right.bind (run row27029Orientation.signs 20 0xb451a287a17582b380437031325073b873b571b570b584b354b3b04350b1b781b451b051b431b031)) = box27029_15_gram99_run0 := by decide +kernel

private theorem box27029_15_gram99_run : box27029_15_gram95_right.bind (run row27029Orientation.signs 20 0xb451a287a17582b380437031325073b873b571b570b584b354b3b04350b1b781b451b051b431b031) = box27029_15_gram99_run0 :=
  box27029_15_gram99_run0_eq

private def box27029_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram99_run0 0 0 3 11 (-46084288395890) false).map Grid.toRows)
private def box27029_15_gram99_left : Option (Grid 12) := box27029_15_gram99_leftRows.map Grid.ofRows
private theorem box27029_15_gram99_left_eq : splitChild? row27029Orientation.signs box27029_15_gram99_run0 0 0 3 11 (-46084288395890) false = box27029_15_gram99_left := by decide +kernel

private def box27029_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram99_run0 0 0 3 11 (-46084288395890) true).map Grid.toRows)
private def box27029_15_gram99_right : Option (Grid 12) := box27029_15_gram99_rightRows.map Grid.ofRows
private theorem box27029_15_gram99_right_eq : splitChild? row27029Orientation.signs box27029_15_gram99_run0 0 0 3 11 (-46084288395890) true = box27029_15_gram99_right := by decide +kernel

private def box27029_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram99_left.bind (run row27029Orientation.signs 32 0x312032a72175a3b4a2b3b273b4a073b871b5ba75b783a072703173a5a253a3b8a3b4a4b3a372a2803250a3b873b870b5a0b480b3b043a07270b150b1b431b031))).map Grid.toRows)
private def box27029_15_gram100_run0 : Option (Grid 12) := box27029_15_gram100_run0Rows.map Grid.ofRows
private theorem box27029_15_gram100_run0_eq : (box27029_15_gram99_left.bind (run row27029Orientation.signs 32 0x312032a72175a3b4a2b3b273b4a073b871b5ba75b783a072703173a5a253a3b8a3b4a4b3a372a2803250a3b873b870b5a0b480b3b043a07270b150b1b431b031)) = box27029_15_gram100_run0 := by decide +kernel

private theorem box27029_15_gram100_run : box27029_15_gram99_left.bind (run row27029Orientation.signs 32 0x312032a72175a3b4a2b3b273b4a073b871b5ba75b783a072703173a5a253a3b8a3b4a4b3a372a2803250a3b873b870b5a0b480b3b043a07270b150b1b431b031) = box27029_15_gram100_run0 :=
  box27029_15_gram100_run0_eq

def box27029_15_gram100 : Tree 12 := .close 32 0x312032a72175a3b4a2b3b273b4a073b871b5ba75b783a072703173a5a253a3b8a3b4a4b3a372a2803250a3b873b870b5a0b480b3b043a07270b150b1b431b031
private theorem box27029_15_gram100_checked : box27029_15_gram100.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram99_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram100_run (by decide +kernel)

private def box27029_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram99_right.bind (run row27029Orientation.signs 32 0x64a973b871b573a5ba75a3b463b4a6b3a2b361b3b783b263a38263726152763264a973b873a5ba75a3b463b4a6b365b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b2636372763264a973b873a5ba7563b4a6b3b783a382637264a973a5a6b3a4b3a2b3a382637273a5a3b476b161b582b3a382b2712180325063b8a4b382b38043a37250b18671a271a28021803250a0b484b382b381b380b3b043a07250b1b431))).map Grid.toRows)
private def box27029_15_gram101_run0 : Option (Grid 12) := box27029_15_gram101_run0Rows.map Grid.ofRows
private theorem box27029_15_gram101_run0_eq : (box27029_15_gram99_right.bind (run row27029Orientation.signs 32 0x64a973b871b573a5ba75a3b463b4a6b3a2b361b3b783b263a38263726152763264a973b873a5ba75a3b463b4a6b365b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b2636372763264a973b873a5ba7563b4a6b3b783a382637264a973a5a6b3a4b3a2b3a382637273a5a3b476b161b582b3a382b2712180325063b8a4b382b38043a37250b18671a271a28021803250a0b484b382b381b380b3b043a07250b1b431)) = box27029_15_gram101_run0 := by decide +kernel

private def box27029_15_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram101_run0.bind (run row27029Orientation.signs 32 0x64a973b871b573a5ba75a3b463b4a6b3a2b361b3b783b263a38263726152763264a973b873a5ba75a3b463b4a6b365b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b2636372763264a973b873a5ba7563b4a6b3b783a382637264a973a5a6b3a4b3))).map Grid.toRows)
private def box27029_15_gram101_run32 : Option (Grid 12) := box27029_15_gram101_run32Rows.map Grid.ofRows
private theorem box27029_15_gram101_run32_eq : (box27029_15_gram101_run0.bind (run row27029Orientation.signs 32 0x64a973b871b573a5ba75a3b463b4a6b3a2b361b3b783b263a38263726152763264a973b873a5ba75a3b463b4a6b365b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b2636372763264a973b873a5ba7563b4a6b3b783a382637264a973a5a6b3a4b3)) = box27029_15_gram101_run32 := by decide +kernel

private def box27029_15_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram101_run32.bind (run row27029Orientation.signs 32 0x64a973b871b573a5ba75a3b463b4a6b3a2b361b3b783b263a38263726152763264a973b873a5ba75a3b463b4a6b365b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4))).map Grid.toRows)
private def box27029_15_gram101_run64 : Option (Grid 12) := box27029_15_gram101_run64Rows.map Grid.ofRows
private theorem box27029_15_gram101_run64_eq : (box27029_15_gram101_run32.bind (run row27029Orientation.signs 32 0x64a973b871b573a5ba75a3b463b4a6b3a2b361b3b783b263a38263726152763264a973b873a5ba75a3b463b4a6b365b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4)) = box27029_15_gram101_run64 := by decide +kernel

private def box27029_15_gram101_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram101_run64.bind (run row27029Orientation.signs 17 0x64a973b871b573a5ba75a3b463b4a6b3a2b361b3b783b263a38263726152763264a9))).map Grid.toRows)
private def box27029_15_gram101_run96 : Option (Grid 12) := box27029_15_gram101_run96Rows.map Grid.ofRows
private theorem box27029_15_gram101_run96_eq : (box27029_15_gram101_run64.bind (run row27029Orientation.signs 17 0x64a973b871b573a5ba75a3b463b4a6b3a2b361b3b783b263a38263726152763264a9)) = box27029_15_gram101_run96 := by decide +kernel

private theorem box27029_15_gram101_run : box27029_15_gram99_right.bind (run row27029Orientation.signs 113 0x64a973b871b573a5ba75a3b463b4a6b3a2b361b3b783b263a38263726152763264a973b873a5ba75a3b463b4a6b365b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b2636372763264a973b873a5ba7563b4a6b3b783a382637264a973a5a6b3a4b3a2b3a382637273a5a3b476b161b582b3a382b2712180325063b8a4b382b38043a37250b18671a271a28021803250a0b484b382b381b380b3b043a07250b1b431) = box27029_15_gram101_run96 :=
  run_from_eq row27029Orientation.signs 32 81 0x64a973b871b573a5ba75a3b463b4a6b3a2b361b3b783b263a38263726152763264a973b873a5ba75a3b463b4a6b365b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b2636372763264a973b873a5ba7563b4a6b3b783a382637264a973a5a6b3a4b3a2b3a382637273a5a3b476b161b582b3a382b2712180325063b8a4b382b38043a37250b18671a271a28021803250a0b484b382b381b380b3b043a07250b1b431 box27029_15_gram101_run0_eq (run_from_eq row27029Orientation.signs 32 49 0x64a973b871b573a5ba75a3b463b4a6b3a2b361b3b783b263a38263726152763264a973b873a5ba75a3b463b4a6b365b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b2636372763264a973b873a5ba7563b4a6b3b783a382637264a973a5a6b3a4b3 box27029_15_gram101_run32_eq (run_from_eq row27029Orientation.signs 32 17 0x64a973b871b573a5ba75a3b463b4a6b3a2b361b3b783b263a38263726152763264a973b873a5ba75a3b463b4a6b365b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4 box27029_15_gram101_run64_eq (box27029_15_gram101_run96_eq)))

private def box27029_15_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram101_run96 0 0 1 11 (144569110568906) false).map Grid.toRows)
private def box27029_15_gram101_left : Option (Grid 12) := box27029_15_gram101_leftRows.map Grid.ofRows
private theorem box27029_15_gram101_left_eq : splitChild? row27029Orientation.signs box27029_15_gram101_run96 0 0 1 11 (144569110568906) false = box27029_15_gram101_left := by decide +kernel

private def box27029_15_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram101_run96 0 0 1 11 (144569110568906) true).map Grid.toRows)
private def box27029_15_gram101_right : Option (Grid 12) := box27029_15_gram101_rightRows.map Grid.ofRows
private theorem box27029_15_gram101_right_eq : splitChild? row27029Orientation.signs box27029_15_gram101_run96 0 0 1 11 (144569110568906) true = box27029_15_gram101_right := by decide +kernel

private def box27029_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram101_left.bind (run row27029Orientation.signs 5 0x42b6b25353b1b43142b0))).map Grid.toRows)
private def box27029_15_gram102_run0 : Option (Grid 12) := box27029_15_gram102_run0Rows.map Grid.ofRows
private theorem box27029_15_gram102_run0_eq : (box27029_15_gram101_left.bind (run row27029Orientation.signs 5 0x42b6b25353b1b43142b0)) = box27029_15_gram102_run0 := by decide +kernel

private theorem box27029_15_gram102_run : box27029_15_gram101_left.bind (run row27029Orientation.signs 5 0x42b6b25353b1b43142b0) = box27029_15_gram102_run0 :=
  box27029_15_gram102_run0_eq

def box27029_15_gram102 : Tree 12 := .close 5 0x42b6b25353b1b43142b0
private theorem box27029_15_gram102_checked : box27029_15_gram102.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram101_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram102_run (by decide +kernel)

private def box27029_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram101_right.bind (run row27029Orientation.signs 32 0x32b663b4b2a3b263a38263727632a87182712180325064a973b832a871b573a5ba75a3b463b4a1b4a6b3a4b3a2b381b380b3b783a3826372a17276b153b150b1b781b431b031))).map Grid.toRows)
private def box27029_15_gram103_run0 : Option (Grid 12) := box27029_15_gram103_run0Rows.map Grid.ofRows
private theorem box27029_15_gram103_run0_eq : (box27029_15_gram101_right.bind (run row27029Orientation.signs 32 0x32b663b4b2a3b263a38263727632a87182712180325064a973b832a871b573a5ba75a3b463b4a1b4a6b3a4b3a2b381b380b3b783a3826372a17276b153b150b1b781b431b031)) = box27029_15_gram103_run0 := by decide +kernel

private def box27029_15_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram103_run0.bind (run row27029Orientation.signs 3 0x32b663b4b2a3))).map Grid.toRows)
private def box27029_15_gram103_run32 : Option (Grid 12) := box27029_15_gram103_run32Rows.map Grid.ofRows
private theorem box27029_15_gram103_run32_eq : (box27029_15_gram103_run0.bind (run row27029Orientation.signs 3 0x32b663b4b2a3)) = box27029_15_gram103_run32 := by decide +kernel

private theorem box27029_15_gram103_run : box27029_15_gram101_right.bind (run row27029Orientation.signs 35 0x32b663b4b2a3b263a38263727632a87182712180325064a973b832a871b573a5ba75a3b463b4a1b4a6b3a4b3a2b381b380b3b783a3826372a17276b153b150b1b781b431b031) = box27029_15_gram103_run32 :=
  run_from_eq row27029Orientation.signs 32 3 0x32b663b4b2a3b263a38263727632a87182712180325064a973b832a871b573a5ba75a3b463b4a1b4a6b3a4b3a2b381b380b3b783a3826372a17276b153b150b1b781b431b031 box27029_15_gram103_run0_eq (box27029_15_gram103_run32_eq)

def box27029_15_gram103 : Tree 12 := .close 35 0x32b663b4b2a3b263a38263727632a87182712180325064a973b832a871b573a5ba75a3b463b4a1b4a6b3a4b3a2b381b380b3b783a3826372a17276b153b150b1b781b431b031
private theorem box27029_15_gram103_checked : box27029_15_gram103.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram101_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram103_run (by decide +kernel)

def box27029_15_gram101 : Tree 12 := .split 113 0x64a973b871b573a5ba75a3b463b4a6b3a2b361b3b783b263a38263726152763264a973b873a5ba75a3b463b4a6b365b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b263a3826372763264a973b873a5ba75a3b463b4a6b3a2b3b783b2636372763264a973b873a5ba7563b4a6b3b783a382637264a973a5a6b3a4b3a2b3a382637273a5a3b476b161b582b3a382b2712180325063b8a4b382b38043a37250b18671a271a28021803250a0b484b382b381b380b3b043a07250b1b431 1 11 (144569110568906) box27029_15_gram102 box27029_15_gram103
private theorem box27029_15_gram101_checked : box27029_15_gram101.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram99_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram101_run box27029_15_gram101_left_eq box27029_15_gram101_right_eq box27029_15_gram102_checked box27029_15_gram103_checked

def box27029_15_gram99 : Tree 12 := .split 20 0xb451a287a17582b380437031325073b873b571b570b584b354b3b04350b1b781b451b051b431b031 3 11 (-46084288395890) box27029_15_gram100 box27029_15_gram101
private theorem box27029_15_gram99_checked : box27029_15_gram99.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram95_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram99_run box27029_15_gram99_left_eq box27029_15_gram99_right_eq box27029_15_gram100_checked box27029_15_gram101_checked

def box27029_15_gram95 : Tree 12 := .split 6 0xb45154104210a3b850b1b031 1 11 (139559130024250) box27029_15_gram96 box27029_15_gram99
private theorem box27029_15_gram95_checked : box27029_15_gram95.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram94_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram95_run box27029_15_gram95_left_eq box27029_15_gram95_right_eq box27029_15_gram96_checked box27029_15_gram99_checked

private def box27029_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram94_right.bind (run row27029Orientation.signs 7 0x4283b410a3b8658785b382b3b031))).map Grid.toRows)
private def box27029_15_gram104_run0 : Option (Grid 12) := box27029_15_gram104_run0Rows.map Grid.ofRows
private theorem box27029_15_gram104_run0_eq : (box27029_15_gram94_right.bind (run row27029Orientation.signs 7 0x4283b410a3b8658785b382b3b031)) = box27029_15_gram104_run0 := by decide +kernel

private theorem box27029_15_gram104_run : box27029_15_gram94_right.bind (run row27029Orientation.signs 7 0x4283b410a3b8658785b382b3b031) = box27029_15_gram104_run0 :=
  box27029_15_gram104_run0_eq

private def box27029_15_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram104_run0 0 0 1 11 (139559130024250) false).map Grid.toRows)
private def box27029_15_gram104_left : Option (Grid 12) := box27029_15_gram104_leftRows.map Grid.ofRows
private theorem box27029_15_gram104_left_eq : splitChild? row27029Orientation.signs box27029_15_gram104_run0 0 0 1 11 (139559130024250) false = box27029_15_gram104_left := by decide +kernel

private def box27029_15_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram104_run0 0 0 1 11 (139559130024250) true).map Grid.toRows)
private def box27029_15_gram104_right : Option (Grid 12) := box27029_15_gram104_rightRows.map Grid.ofRows
private theorem box27029_15_gram104_right_eq : splitChild? row27029Orientation.signs box27029_15_gram104_run0 0 0 1 11 (139559130024250) true = box27029_15_gram104_right := by decide +kernel

private def box27029_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram104_left.bind (run row27029Orientation.signs 32 0x6420429692b460b4b964b26464b342b3b463b2636352321064a942b663b4a6b365b3a4b3b253a3826352a3b1a27182712180321064a971b5ba75a175a3b4a6b365b3a4b3a3b18271b721635071b5ba7565b3a172b7212180635065b3a2b382b3b2536372321063b873b571b58671b271b7213280218082b3b253814380433250a3b4a4b384b376b153b160b150b1b431b031))).map Grid.toRows)
private def box27029_15_gram105_run0 : Option (Grid 12) := box27029_15_gram105_run0Rows.map Grid.ofRows
private theorem box27029_15_gram105_run0_eq : (box27029_15_gram104_left.bind (run row27029Orientation.signs 32 0x6420429692b460b4b964b26464b342b3b463b2636352321064a942b663b4a6b365b3a4b3b253a3826352a3b1a27182712180321064a971b5ba75a175a3b4a6b365b3a4b3a3b18271b721635071b5ba7565b3a172b7212180635065b3a2b382b3b2536372321063b873b571b58671b271b7213280218082b3b253814380433250a3b4a4b384b376b153b160b150b1b431b031)) = box27029_15_gram105_run0 := by decide +kernel

private def box27029_15_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram105_run0.bind (run row27029Orientation.signs 32 0x6420429692b460b4b964b26464b342b3b463b2636352321064a942b663b4a6b365b3a4b3b253a3826352a3b1a27182712180321064a971b5ba75a175a3b4a6b365b3a4b3a3b18271b721635071b5ba7565b3))).map Grid.toRows)
private def box27029_15_gram105_run32 : Option (Grid 12) := box27029_15_gram105_run32Rows.map Grid.ofRows
private theorem box27029_15_gram105_run32_eq : (box27029_15_gram105_run0.bind (run row27029Orientation.signs 32 0x6420429692b460b4b964b26464b342b3b463b2636352321064a942b663b4a6b365b3a4b3b253a3826352a3b1a27182712180321064a971b5ba75a175a3b4a6b365b3a4b3a3b18271b721635071b5ba7565b3)) = box27029_15_gram105_run32 := by decide +kernel

private def box27029_15_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram105_run32.bind (run row27029Orientation.signs 9 0x6420429692b460b4b964b26464b342b3b463))).map Grid.toRows)
private def box27029_15_gram105_run64 : Option (Grid 12) := box27029_15_gram105_run64Rows.map Grid.ofRows
private theorem box27029_15_gram105_run64_eq : (box27029_15_gram105_run32.bind (run row27029Orientation.signs 9 0x6420429692b460b4b964b26464b342b3b463)) = box27029_15_gram105_run64 := by decide +kernel

private theorem box27029_15_gram105_run : box27029_15_gram104_left.bind (run row27029Orientation.signs 73 0x6420429692b460b4b964b26464b342b3b463b2636352321064a942b663b4a6b365b3a4b3b253a3826352a3b1a27182712180321064a971b5ba75a175a3b4a6b365b3a4b3a3b18271b721635071b5ba7565b3a172b7212180635065b3a2b382b3b2536372321063b873b571b58671b271b7213280218082b3b253814380433250a3b4a4b384b376b153b160b150b1b431b031) = box27029_15_gram105_run64 :=
  run_from_eq row27029Orientation.signs 32 41 0x6420429692b460b4b964b26464b342b3b463b2636352321064a942b663b4a6b365b3a4b3b253a3826352a3b1a27182712180321064a971b5ba75a175a3b4a6b365b3a4b3a3b18271b721635071b5ba7565b3a172b7212180635065b3a2b382b3b2536372321063b873b571b58671b271b7213280218082b3b253814380433250a3b4a4b384b376b153b160b150b1b431b031 box27029_15_gram105_run0_eq (run_from_eq row27029Orientation.signs 32 9 0x6420429692b460b4b964b26464b342b3b463b2636352321064a942b663b4a6b365b3a4b3b253a3826352a3b1a27182712180321064a971b5ba75a175a3b4a6b365b3a4b3a3b18271b721635071b5ba7565b3 box27029_15_gram105_run32_eq (box27029_15_gram105_run64_eq))

def box27029_15_gram105 : Tree 12 := .close 73 0x6420429692b460b4b964b26464b342b3b463b2636352321064a942b663b4a6b365b3a4b3b253a3826352a3b1a27182712180321064a971b5ba75a175a3b4a6b365b3a4b3a3b18271b721635071b5ba7565b3a172b7212180635065b3a2b382b3b2536372321063b873b571b58671b271b7213280218082b3b253814380433250a3b4a4b384b376b153b160b150b1b431b031
private theorem box27029_15_gram105_checked : box27029_15_gram105.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram104_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram105_run (by decide +kernel)

private def box27029_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram104_right.bind (run row27029Orientation.signs 32 0xb0626042b2514231b24021406420321064a942b6217560b4a6b3b253a382637282714231321064a932b871b52175a3b4a6b3a4b3a3826372a2718271b72163b871b573a5ba75a1752175a3b4a38276b1a3b18671a271b721218071b5ba7582b3b253a172b7212180325032b8a2b382b3b283b2538143804350b1325071b561b5a4b384b3b04353b150b1b781b431b031))).map Grid.toRows)
private def box27029_15_gram106_run0 : Option (Grid 12) := box27029_15_gram106_run0Rows.map Grid.ofRows
private theorem box27029_15_gram106_run0_eq : (box27029_15_gram104_right.bind (run row27029Orientation.signs 32 0xb0626042b2514231b24021406420321064a942b6217560b4a6b3b253a382637282714231321064a932b871b52175a3b4a6b3a4b3a3826372a2718271b72163b871b573a5ba75a1752175a3b4a38276b1a3b18671a271b721218071b5ba7582b3b253a172b7212180325032b8a2b382b3b283b2538143804350b1325071b561b5a4b384b3b04353b150b1b781b431b031)) = box27029_15_gram106_run0 := by decide +kernel

private def box27029_15_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram106_run0.bind (run row27029Orientation.signs 32 0xb0626042b2514231b24021406420321064a942b6217560b4a6b3b253a382637282714231321064a932b871b52175a3b4a6b3a4b3a3826372a2718271b72163b871b573a5ba75a1752175a3b4a38276b1))).map Grid.toRows)
private def box27029_15_gram106_run32 : Option (Grid 12) := box27029_15_gram106_run32Rows.map Grid.ofRows
private theorem box27029_15_gram106_run32_eq : (box27029_15_gram106_run0.bind (run row27029Orientation.signs 32 0xb0626042b2514231b24021406420321064a942b6217560b4a6b3b253a382637282714231321064a932b871b52175a3b4a6b3a4b3a3826372a2718271b72163b871b573a5ba75a1752175a3b4a38276b1)) = box27029_15_gram106_run32 := by decide +kernel

private def box27029_15_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram106_run32.bind (run row27029Orientation.signs 8 0xb0626042b2514231b240214064203210))).map Grid.toRows)
private def box27029_15_gram106_run64 : Option (Grid 12) := box27029_15_gram106_run64Rows.map Grid.ofRows
private theorem box27029_15_gram106_run64_eq : (box27029_15_gram106_run32.bind (run row27029Orientation.signs 8 0xb0626042b2514231b240214064203210)) = box27029_15_gram106_run64 := by decide +kernel

private theorem box27029_15_gram106_run : box27029_15_gram104_right.bind (run row27029Orientation.signs 72 0xb0626042b2514231b24021406420321064a942b6217560b4a6b3b253a382637282714231321064a932b871b52175a3b4a6b3a4b3a3826372a2718271b72163b871b573a5ba75a1752175a3b4a38276b1a3b18671a271b721218071b5ba7582b3b253a172b7212180325032b8a2b382b3b283b2538143804350b1325071b561b5a4b384b3b04353b150b1b781b431b031) = box27029_15_gram106_run64 :=
  run_from_eq row27029Orientation.signs 32 40 0xb0626042b2514231b24021406420321064a942b6217560b4a6b3b253a382637282714231321064a932b871b52175a3b4a6b3a4b3a3826372a2718271b72163b871b573a5ba75a1752175a3b4a38276b1a3b18671a271b721218071b5ba7582b3b253a172b7212180325032b8a2b382b3b283b2538143804350b1325071b561b5a4b384b3b04353b150b1b781b431b031 box27029_15_gram106_run0_eq (run_from_eq row27029Orientation.signs 32 8 0xb0626042b2514231b24021406420321064a942b6217560b4a6b3b253a382637282714231321064a932b871b52175a3b4a6b3a4b3a3826372a2718271b72163b871b573a5ba75a1752175a3b4a38276b1 box27029_15_gram106_run32_eq (box27029_15_gram106_run64_eq))

def box27029_15_gram106 : Tree 12 := .close 72 0xb0626042b2514231b24021406420321064a942b6217560b4a6b3b253a382637282714231321064a932b871b52175a3b4a6b3a4b3a3826372a2718271b72163b871b573a5ba75a1752175a3b4a38276b1a3b18671a271b721218071b5ba7582b3b253a172b7212180325032b8a2b382b3b283b2538143804350b1325071b561b5a4b384b3b04353b150b1b781b431b031
private theorem box27029_15_gram106_checked : box27029_15_gram106.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram104_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram106_run (by decide +kernel)

def box27029_15_gram104 : Tree 12 := .split 7 0x4283b410a3b8658785b382b3b031 1 11 (139559130024250) box27029_15_gram105 box27029_15_gram106
private theorem box27029_15_gram104_checked : box27029_15_gram104.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram94_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram104_run box27029_15_gram104_left_eq box27029_15_gram104_right_eq box27029_15_gram105_checked box27029_15_gram106_checked

def box27029_15_gram94 : Tree 12 := .split 6 0xb05350b1b451a051b043b431 3 11 (-40681649581794) box27029_15_gram95 box27029_15_gram104
private theorem box27029_15_gram94_checked : box27029_15_gram94.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram93_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram94_run box27029_15_gram94_left_eq box27029_15_gram94_right_eq box27029_15_gram95_checked box27029_15_gram104_checked

private def box27029_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram93_right.bind (run row27029Orientation.signs 12 0xa175b451a0515410a2b773b571b5ba7550b1b781b051b031))).map Grid.toRows)
private def box27029_15_gram107_run0 : Option (Grid 12) := box27029_15_gram107_run0Rows.map Grid.ofRows
private theorem box27029_15_gram107_run0_eq : (box27029_15_gram93_right.bind (run row27029Orientation.signs 12 0xa175b451a0515410a2b773b571b5ba7550b1b781b051b031)) = box27029_15_gram107_run0 := by decide +kernel

private theorem box27029_15_gram107_run : box27029_15_gram93_right.bind (run row27029Orientation.signs 12 0xa175b451a0515410a2b773b571b5ba7550b1b781b051b031) = box27029_15_gram107_run0 :=
  box27029_15_gram107_run0_eq

private def box27029_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram107_run0 0 0 3 11 (-40681649581794) false).map Grid.toRows)
private def box27029_15_gram107_left : Option (Grid 12) := box27029_15_gram107_leftRows.map Grid.ofRows
private theorem box27029_15_gram107_left_eq : splitChild? row27029Orientation.signs box27029_15_gram107_run0 0 0 3 11 (-40681649581794) false = box27029_15_gram107_left := by decide +kernel

private def box27029_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram107_run0 0 0 3 11 (-40681649581794) true).map Grid.toRows)
private def box27029_15_gram107_right : Option (Grid 12) := box27029_15_gram107_rightRows.map Grid.ofRows
private theorem box27029_15_gram107_right_eq : splitChild? row27029Orientation.signs box27029_15_gram107_run0 0 0 3 11 (-40681649581794) true = box27029_15_gram107_right := by decide +kernel

private def box27029_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram107_left.bind (run row27029Orientation.signs 32 0x321032a721a7a1b571b573a5a3b4a2b3b273b143a372b4a0a2802180ba40321021a7a1b5a1b38043a072a280a3b4a0b484b382b38043a072a481b451703154b032502150a3b873b870b584b381b380b3b04350b1b431b031))).map Grid.toRows)
private def box27029_15_gram108_run0 : Option (Grid 12) := box27029_15_gram108_run0Rows.map Grid.ofRows
private theorem box27029_15_gram108_run0_eq : (box27029_15_gram107_left.bind (run row27029Orientation.signs 32 0x321032a721a7a1b571b573a5a3b4a2b3b273b143a372b4a0a2802180ba40321021a7a1b5a1b38043a072a280a3b4a0b484b382b38043a072a481b451703154b032502150a3b873b870b584b381b380b3b04350b1b431b031)) = box27029_15_gram108_run0 := by decide +kernel

private def box27029_15_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram108_run0.bind (run row27029Orientation.signs 12 0x321032a721a7a1b571b573a5a3b4a2b3b273b143a372b4a0))).map Grid.toRows)
private def box27029_15_gram108_run32 : Option (Grid 12) := box27029_15_gram108_run32Rows.map Grid.ofRows
private theorem box27029_15_gram108_run32_eq : (box27029_15_gram108_run0.bind (run row27029Orientation.signs 12 0x321032a721a7a1b571b573a5a3b4a2b3b273b143a372b4a0)) = box27029_15_gram108_run32 := by decide +kernel

private theorem box27029_15_gram108_run : box27029_15_gram107_left.bind (run row27029Orientation.signs 44 0x321032a721a7a1b571b573a5a3b4a2b3b273b143a372b4a0a2802180ba40321021a7a1b5a1b38043a072a280a3b4a0b484b382b38043a072a481b451703154b032502150a3b873b870b584b381b380b3b04350b1b431b031) = box27029_15_gram108_run32 :=
  run_from_eq row27029Orientation.signs 32 12 0x321032a721a7a1b571b573a5a3b4a2b3b273b143a372b4a0a2802180ba40321021a7a1b5a1b38043a072a280a3b4a0b484b382b38043a072a481b451703154b032502150a3b873b870b584b381b380b3b04350b1b431b031 box27029_15_gram108_run0_eq (box27029_15_gram108_run32_eq)

def box27029_15_gram108 : Tree 12 := .close 44 0x321032a721a7a1b571b573a5a3b4a2b3b273b143a372b4a0a2802180ba40321021a7a1b5a1b38043a072a280a3b4a0b484b382b38043a072a481b451703154b032502150a3b873b870b584b381b380b3b04350b1b431b031
private theorem box27029_15_gram108_checked : box27029_15_gram108.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram107_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram108_run (by decide +kernel)

private def box27029_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram107_right.bind (run row27029Orientation.signs 7 0xb27582b33250a3b854b380b3b431))).map Grid.toRows)
private def box27029_15_gram109_run0 : Option (Grid 12) := box27029_15_gram109_run0Rows.map Grid.ofRows
private theorem box27029_15_gram109_run0_eq : (box27029_15_gram107_right.bind (run row27029Orientation.signs 7 0xb27582b33250a3b854b380b3b431)) = box27029_15_gram109_run0 := by decide +kernel

private theorem box27029_15_gram109_run : box27029_15_gram107_right.bind (run row27029Orientation.signs 7 0xb27582b33250a3b854b380b3b431) = box27029_15_gram109_run0 :=
  box27029_15_gram109_run0_eq

private def box27029_15_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram109_run0 0 0 1 11 (159599052202875) false).map Grid.toRows)
private def box27029_15_gram109_left : Option (Grid 12) := box27029_15_gram109_leftRows.map Grid.ofRows
private theorem box27029_15_gram109_left_eq : splitChild? row27029Orientation.signs box27029_15_gram109_run0 0 0 1 11 (159599052202875) false = box27029_15_gram109_left := by decide +kernel

private def box27029_15_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram109_run0 0 0 1 11 (159599052202875) true).map Grid.toRows)
private def box27029_15_gram109_right : Option (Grid 12) := box27029_15_gram109_rightRows.map Grid.ofRows
private theorem box27029_15_gram109_right_eq : splitChild? row27029Orientation.signs box27029_15_gram109_run0 0 0 1 11 (159599052202875) true = box27029_15_gram109_right := by decide +kernel

private def box27029_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram109_left.bind (run row27029Orientation.signs 14 0x321032b8218721b582b3b283b2538271321021a7a1b571b5a2b32180))).map Grid.toRows)
private def box27029_15_gram110_run0 : Option (Grid 12) := box27029_15_gram110_run0Rows.map Grid.ofRows
private theorem box27029_15_gram110_run0_eq : (box27029_15_gram109_left.bind (run row27029Orientation.signs 14 0x321032b8218721b582b3b283b2538271321021a7a1b571b5a2b32180)) = box27029_15_gram110_run0 := by decide +kernel

private theorem box27029_15_gram110_run : box27029_15_gram109_left.bind (run row27029Orientation.signs 14 0x321032b8218721b582b3b283b2538271321021a7a1b571b5a2b32180) = box27029_15_gram110_run0 :=
  box27029_15_gram110_run0_eq

def box27029_15_gram110 : Tree 12 := .close 14 0x321032b8218721b582b3b283b2538271321021a7a1b571b5a2b32180
private theorem box27029_15_gram110_checked : box27029_15_gram110.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram109_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram110_run (by decide +kernel)

private def box27029_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram109_right.bind (run row27029Orientation.signs 13 0x321032ba21a7a1b5ba75b275a3b4a4b3a2b3b781b451b4312180))).map Grid.toRows)
private def box27029_15_gram111_run0 : Option (Grid 12) := box27029_15_gram111_run0Rows.map Grid.ofRows
private theorem box27029_15_gram111_run0_eq : (box27029_15_gram109_right.bind (run row27029Orientation.signs 13 0x321032ba21a7a1b5ba75b275a3b4a4b3a2b3b781b451b4312180)) = box27029_15_gram111_run0 := by decide +kernel

private theorem box27029_15_gram111_run : box27029_15_gram109_right.bind (run row27029Orientation.signs 13 0x321032ba21a7a1b5ba75b275a3b4a4b3a2b3b781b451b4312180) = box27029_15_gram111_run0 :=
  box27029_15_gram111_run0_eq

def box27029_15_gram111 : Tree 12 := .close 13 0x321032ba21a7a1b5ba75b275a3b4a4b3a2b3b781b451b4312180
private theorem box27029_15_gram111_checked : box27029_15_gram111.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram109_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram111_run (by decide +kernel)

def box27029_15_gram109 : Tree 12 := .split 7 0xb27582b33250a3b854b380b3b431 1 11 (159599052202875) box27029_15_gram110 box27029_15_gram111
private theorem box27029_15_gram109_checked : box27029_15_gram109.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram107_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram109_run box27029_15_gram109_left_eq box27029_15_gram109_right_eq box27029_15_gram110_checked box27029_15_gram111_checked

def box27029_15_gram107 : Tree 12 := .split 12 0xa175b451a0515410a2b773b571b5ba7550b1b781b051b031 3 11 (-40681649581794) box27029_15_gram108 box27029_15_gram109
private theorem box27029_15_gram107_checked : box27029_15_gram107.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram93_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram107_run box27029_15_gram107_left_eq box27029_15_gram107_right_eq box27029_15_gram108_checked box27029_15_gram109_checked

def box27029_15_gram93 : Tree 12 := .split 0 0x0 1 11 (149579091113563) box27029_15_gram94 box27029_15_gram107
theorem box27029_15_gram93_checked : box27029_15_gram93.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram83_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram93_run box27029_15_gram93_left_eq box27029_15_gram93_right_eq box27029_15_gram94_checked box27029_15_gram107_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
