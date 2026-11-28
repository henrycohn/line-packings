module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box10.Bounds

/-! # Gram checks for row 13172 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13172_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_10_gram1_left.bind (run row13172Orientation.signs 2 0x875353a7))).map Grid.toRows)
private def box13172_10_gram2_run0 : Option (Grid 12) := box13172_10_gram2_run0Rows.map Grid.ofRows
private theorem box13172_10_gram2_run0_eq : (box13172_10_gram1_left.bind (run row13172Orientation.signs 2 0x875353a7)) = box13172_10_gram2_run0 := by decide +kernel

private theorem box13172_10_gram2_run : box13172_10_gram1_left.bind (run row13172Orientation.signs 2 0x875353a7) = box13172_10_gram2_run0 :=
  box13172_10_gram2_run0_eq

private def box13172_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_10_gram2_run0 0 0 3 4 (67438965126925) false).map Grid.toRows)
private def box13172_10_gram2_left : Option (Grid 12) := box13172_10_gram2_leftRows.map Grid.ofRows
private theorem box13172_10_gram2_left_eq : splitChild? row13172Orientation.signs box13172_10_gram2_run0 0 0 3 4 (67438965126925) false = box13172_10_gram2_left := by decide +kernel

private def box13172_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_10_gram2_run0 0 0 3 4 (67438965126925) true).map Grid.toRows)
private def box13172_10_gram2_right : Option (Grid 12) := box13172_10_gram2_rightRows.map Grid.ofRows
private theorem box13172_10_gram2_right_eq : splitChild? row13172Orientation.signs box13172_10_gram2_run0 0 0 3 4 (67438965126925) true = box13172_10_gram2_right := by decide +kernel

private def box13172_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_10_gram2_left.bind (run row13172Orientation.signs 2 0xa0b44031))).map Grid.toRows)
private def box13172_10_gram3_run0 : Option (Grid 12) := box13172_10_gram3_run0Rows.map Grid.ofRows
private theorem box13172_10_gram3_run0_eq : (box13172_10_gram2_left.bind (run row13172Orientation.signs 2 0xa0b44031)) = box13172_10_gram3_run0 := by decide +kernel

private theorem box13172_10_gram3_run : box13172_10_gram2_left.bind (run row13172Orientation.signs 2 0xa0b44031) = box13172_10_gram3_run0 :=
  box13172_10_gram3_run0_eq

private def box13172_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_10_gram3_run0 0 0 3 10 (-165207202168276) false).map Grid.toRows)
private def box13172_10_gram3_left : Option (Grid 12) := box13172_10_gram3_leftRows.map Grid.ofRows
private theorem box13172_10_gram3_left_eq : splitChild? row13172Orientation.signs box13172_10_gram3_run0 0 0 3 10 (-165207202168276) false = box13172_10_gram3_left := by decide +kernel

private def box13172_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_10_gram3_run0 0 0 3 10 (-165207202168276) true).map Grid.toRows)
private def box13172_10_gram3_right : Option (Grid 12) := box13172_10_gram3_rightRows.map Grid.ofRows
private theorem box13172_10_gram3_right_eq : splitChild? row13172Orientation.signs box13172_10_gram3_run0 0 0 3 10 (-165207202168276) true = box13172_10_gram3_right := by decide +kernel

private def box13172_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_10_gram3_left.bind (run row13172Orientation.signs 32 0xa587a875a5b3a573a853875353a75387b385a3b4a5b3a583a8738753b3a853a853a743a7b385a3b45374a8b3a5b354b3a583a87374bab3a853a843a7b385a3b45374a8b3a5b354b3b783a87374bab3a853a843a7b385a3b4b3a4a5745374a8b354b3b783a87374ba53a843a7b385a3b45374a8b354b3b783a87374ba43a75387b385a3b4a574537454b3b783875374bab385537454b3b7838753b385537454b3b385537454838473875353a7a5b4b3a4a5745483847343a187a070a3a873a173a073a831a031))).map Grid.toRows)
private def box13172_10_gram4_run0 : Option (Grid 12) := box13172_10_gram4_run0Rows.map Grid.ofRows
private theorem box13172_10_gram4_run0_eq : (box13172_10_gram3_left.bind (run row13172Orientation.signs 32 0xa587a875a5b3a573a853875353a75387b385a3b4a5b3a583a8738753b3a853a853a743a7b385a3b45374a8b3a5b354b3a583a87374bab3a853a843a7b385a3b45374a8b3a5b354b3b783a87374bab3a853a843a7b385a3b4b3a4a5745374a8b354b3b783a87374ba53a843a7b385a3b45374a8b354b3b783a87374ba43a75387b385a3b4a574537454b3b783875374bab385537454b3b7838753b385537454b3b385537454838473875353a7a5b4b3a4a5745483847343a187a070a3a873a173a073a831a031)) = box13172_10_gram4_run0 := by decide +kernel

private def box13172_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_10_gram4_run0.bind (run row13172Orientation.signs 32 0xa587a875a5b3a573a853875353a75387b385a3b4a5b3a583a8738753b3a853a853a743a7b385a3b45374a8b3a5b354b3a583a87374bab3a853a843a7b385a3b45374a8b3a5b354b3b783a87374bab3a853a843a7b385a3b4b3a4a5745374a8b354b3b783a87374ba53a843a7b385a3b45374a8b354b3b783a87374ba43a75387b385a3b4a574))).map Grid.toRows)
private def box13172_10_gram4_run32 : Option (Grid 12) := box13172_10_gram4_run32Rows.map Grid.ofRows
private theorem box13172_10_gram4_run32_eq : (box13172_10_gram4_run0.bind (run row13172Orientation.signs 32 0xa587a875a5b3a573a853875353a75387b385a3b4a5b3a583a8738753b3a853a853a743a7b385a3b45374a8b3a5b354b3a583a87374bab3a853a843a7b385a3b45374a8b3a5b354b3b783a87374bab3a853a843a7b385a3b4b3a4a5745374a8b354b3b783a87374ba53a843a7b385a3b45374a8b354b3b783a87374ba43a75387b385a3b4a574)) = box13172_10_gram4_run32 := by decide +kernel

private def box13172_10_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_10_gram4_run32.bind (run row13172Orientation.signs 32 0xa587a875a5b3a573a853875353a75387b385a3b4a5b3a583a8738753b3a853a853a743a7b385a3b45374a8b3a5b354b3a583a87374bab3a853a843a7b385a3b45374a8b3a5b3))).map Grid.toRows)
private def box13172_10_gram4_run64 : Option (Grid 12) := box13172_10_gram4_run64Rows.map Grid.ofRows
private theorem box13172_10_gram4_run64_eq : (box13172_10_gram4_run32.bind (run row13172Orientation.signs 32 0xa587a875a5b3a573a853875353a75387b385a3b4a5b3a583a8738753b3a853a853a743a7b385a3b45374a8b3a5b354b3a583a87374bab3a853a843a7b385a3b45374a8b3a5b3)) = box13172_10_gram4_run64 := by decide +kernel

private def box13172_10_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_10_gram4_run64.bind (run row13172Orientation.signs 3 0xa587a875a5b3))).map Grid.toRows)
private def box13172_10_gram4_run96 : Option (Grid 12) := box13172_10_gram4_run96Rows.map Grid.ofRows
private theorem box13172_10_gram4_run96_eq : (box13172_10_gram4_run64.bind (run row13172Orientation.signs 3 0xa587a875a5b3)) = box13172_10_gram4_run96 := by decide +kernel

private theorem box13172_10_gram4_run : box13172_10_gram3_left.bind (run row13172Orientation.signs 99 0xa587a875a5b3a573a853875353a75387b385a3b4a5b3a583a8738753b3a853a853a743a7b385a3b45374a8b3a5b354b3a583a87374bab3a853a843a7b385a3b45374a8b3a5b354b3b783a87374bab3a853a843a7b385a3b4b3a4a5745374a8b354b3b783a87374ba53a843a7b385a3b45374a8b354b3b783a87374ba43a75387b385a3b4a574537454b3b783875374bab385537454b3b7838753b385537454b3b385537454838473875353a7a5b4b3a4a5745483847343a187a070a3a873a173a073a831a031) = box13172_10_gram4_run96 :=
  run_from_eq row13172Orientation.signs 32 67 0xa587a875a5b3a573a853875353a75387b385a3b4a5b3a583a8738753b3a853a853a743a7b385a3b45374a8b3a5b354b3a583a87374bab3a853a843a7b385a3b45374a8b3a5b354b3b783a87374bab3a853a843a7b385a3b4b3a4a5745374a8b354b3b783a87374ba53a843a7b385a3b45374a8b354b3b783a87374ba43a75387b385a3b4a574537454b3b783875374bab385537454b3b7838753b385537454b3b385537454838473875353a7a5b4b3a4a5745483847343a187a070a3a873a173a073a831a031 box13172_10_gram4_run0_eq (run_from_eq row13172Orientation.signs 32 35 0xa587a875a5b3a573a853875353a75387b385a3b4a5b3a583a8738753b3a853a853a743a7b385a3b45374a8b3a5b354b3a583a87374bab3a853a843a7b385a3b45374a8b3a5b354b3b783a87374bab3a853a843a7b385a3b4b3a4a5745374a8b354b3b783a87374ba53a843a7b385a3b45374a8b354b3b783a87374ba43a75387b385a3b4a574 box13172_10_gram4_run32_eq (run_from_eq row13172Orientation.signs 32 3 0xa587a875a5b3a573a853875353a75387b385a3b4a5b3a583a8738753b3a853a853a743a7b385a3b45374a8b3a5b354b3a583a87374bab3a853a843a7b385a3b45374a8b3a5b3 box13172_10_gram4_run64_eq (box13172_10_gram4_run96_eq)))

def box13172_10_gram4 : Tree 12 := .close 99 0xa587a875a5b3a573a853875353a75387b385a3b4a5b3a583a8738753b3a853a853a743a7b385a3b45374a8b3a5b354b3a583a87374bab3a853a843a7b385a3b45374a8b3a5b354b3b783a87374bab3a853a843a7b385a3b4b3a4a5745374a8b354b3b783a87374ba53a843a7b385a3b45374a8b354b3b783a87374ba43a75387b385a3b4a574537454b3b783875374bab385537454b3b7838753b385537454b3b385537454838473875353a7a5b4b3a4a5745483847343a187a070a3a873a173a073a831a031
private theorem box13172_10_gram4_checked : box13172_10_gram4.checkToFrom row13172Orientation.signs (fun _ => false) box13172_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box13172_10_gram4_run (by decide +kernel)

private def box13172_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_10_gram3_right.bind (run row13172Orientation.signs 32 0x42b5537454b3b3a7b296928653748254b78354834271321093b8b3a893b6b38553745483a8738473875363b8b3a8b38553745483a87384732170873021307043407153a770a3a073))).map Grid.toRows)
private def box13172_10_gram5_run0 : Option (Grid 12) := box13172_10_gram5_run0Rows.map Grid.ofRows
private theorem box13172_10_gram5_run0_eq : (box13172_10_gram3_right.bind (run row13172Orientation.signs 32 0x42b5537454b3b3a7b296928653748254b78354834271321093b8b3a893b6b38553745483a8738473875363b8b3a8b38553745483a87384732170873021307043407153a770a3a073)) = box13172_10_gram5_run0 := by decide +kernel

private def box13172_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_10_gram5_run0.bind (run row13172Orientation.signs 4 0x42b5537454b3b3a7))).map Grid.toRows)
private def box13172_10_gram5_run32 : Option (Grid 12) := box13172_10_gram5_run32Rows.map Grid.ofRows
private theorem box13172_10_gram5_run32_eq : (box13172_10_gram5_run0.bind (run row13172Orientation.signs 4 0x42b5537454b3b3a7)) = box13172_10_gram5_run32 := by decide +kernel

private theorem box13172_10_gram5_run : box13172_10_gram3_right.bind (run row13172Orientation.signs 36 0x42b5537454b3b3a7b296928653748254b78354834271321093b8b3a893b6b38553745483a8738473875363b8b3a8b38553745483a87384732170873021307043407153a770a3a073) = box13172_10_gram5_run32 :=
  run_from_eq row13172Orientation.signs 32 4 0x42b5537454b3b3a7b296928653748254b78354834271321093b8b3a893b6b38553745483a8738473875363b8b3a8b38553745483a87384732170873021307043407153a770a3a073 box13172_10_gram5_run0_eq (box13172_10_gram5_run32_eq)

private def box13172_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_10_gram5_run32 0 0 3 4 (45922341995587) false).map Grid.toRows)
private def box13172_10_gram5_left : Option (Grid 12) := box13172_10_gram5_leftRows.map Grid.ofRows
private theorem box13172_10_gram5_left_eq : splitChild? row13172Orientation.signs box13172_10_gram5_run32 0 0 3 4 (45922341995587) false = box13172_10_gram5_left := by decide +kernel

private def box13172_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_10_gram5_run32 0 0 3 4 (45922341995587) true).map Grid.toRows)
private def box13172_10_gram5_right : Option (Grid 12) := box13172_10_gram5_rightRows.map Grid.ofRows
private theorem box13172_10_gram5_right_eq : splitChild? row13172Orientation.signs box13172_10_gram5_run32 0 0 3 4 (45922341995587) true = box13172_10_gram5_right := by decide +kernel

private def box13172_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_10_gram5_left.bind (run row13172Orientation.signs 4 0x4385537454838473))).map Grid.toRows)
private def box13172_10_gram6_run0 : Option (Grid 12) := box13172_10_gram6_run0Rows.map Grid.ofRows
private theorem box13172_10_gram6_run0_eq : (box13172_10_gram5_left.bind (run row13172Orientation.signs 4 0x4385537454838473)) = box13172_10_gram6_run0 := by decide +kernel

private theorem box13172_10_gram6_run : box13172_10_gram5_left.bind (run row13172Orientation.signs 4 0x4385537454838473) = box13172_10_gram6_run0 :=
  box13172_10_gram6_run0_eq

def box13172_10_gram6 : Tree 12 := .close 4 0x4385537454838473
private theorem box13172_10_gram6_checked : box13172_10_gram6.checkToFrom row13172Orientation.signs (fun _ => false) box13172_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box13172_10_gram6_run (by decide +kernel)

private def box13172_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_10_gram5_right.bind (run row13172Orientation.signs 32 0x32a7a29672b5b7a49243a96274323240a9b892a642a6a2969384a873a27387538453b2539243a37232406420a9b860a85387a29642b59384537474835483a873875384539243a072a0713240a9b85387b296a29642b59384537454837183a87387538453924381433240a9b8b29642b5938453745483a873875384539243427053a8b2969286a574537482545483847370434031))).map Grid.toRows)
private def box13172_10_gram7_run0 : Option (Grid 12) := box13172_10_gram7_run0Rows.map Grid.ofRows
private theorem box13172_10_gram7_run0_eq : (box13172_10_gram5_right.bind (run row13172Orientation.signs 32 0x32a7a29672b5b7a49243a96274323240a9b892a642a6a2969384a873a27387538453b2539243a37232406420a9b860a85387a29642b59384537474835483a873875384539243a072a0713240a9b85387b296a29642b59384537454837183a87387538453924381433240a9b8b29642b5938453745483a873875384539243427053a8b2969286a574537482545483847370434031)) = box13172_10_gram7_run0 := by decide +kernel

private def box13172_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_10_gram7_run0.bind (run row13172Orientation.signs 32 0x32a7a29672b5b7a49243a96274323240a9b892a642a6a2969384a873a27387538453b2539243a37232406420a9b860a85387a29642b59384537474835483a873875384539243a072a0713240a9b85387b296a296))).map Grid.toRows)
private def box13172_10_gram7_run32 : Option (Grid 12) := box13172_10_gram7_run32Rows.map Grid.ofRows
private theorem box13172_10_gram7_run32_eq : (box13172_10_gram7_run0.bind (run row13172Orientation.signs 32 0x32a7a29672b5b7a49243a96274323240a9b892a642a6a2969384a873a27387538453b2539243a37232406420a9b860a85387a29642b59384537474835483a873875384539243a072a0713240a9b85387b296a296)) = box13172_10_gram7_run32 := by decide +kernel

private def box13172_10_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_10_gram7_run32.bind (run row13172Orientation.signs 10 0x32a7a29672b5b7a49243a96274323240a9b892a6))).map Grid.toRows)
private def box13172_10_gram7_run64 : Option (Grid 12) := box13172_10_gram7_run64Rows.map Grid.ofRows
private theorem box13172_10_gram7_run64_eq : (box13172_10_gram7_run32.bind (run row13172Orientation.signs 10 0x32a7a29672b5b7a49243a96274323240a9b892a6)) = box13172_10_gram7_run64 := by decide +kernel

private theorem box13172_10_gram7_run : box13172_10_gram5_right.bind (run row13172Orientation.signs 74 0x32a7a29672b5b7a49243a96274323240a9b892a642a6a2969384a873a27387538453b2539243a37232406420a9b860a85387a29642b59384537474835483a873875384539243a072a0713240a9b85387b296a29642b59384537454837183a87387538453924381433240a9b8b29642b5938453745483a873875384539243427053a8b2969286a574537482545483847370434031) = box13172_10_gram7_run64 :=
  run_from_eq row13172Orientation.signs 32 42 0x32a7a29672b5b7a49243a96274323240a9b892a642a6a2969384a873a27387538453b2539243a37232406420a9b860a85387a29642b59384537474835483a873875384539243a072a0713240a9b85387b296a29642b59384537454837183a87387538453924381433240a9b8b29642b5938453745483a873875384539243427053a8b2969286a574537482545483847370434031 box13172_10_gram7_run0_eq (run_from_eq row13172Orientation.signs 32 10 0x32a7a29672b5b7a49243a96274323240a9b892a642a6a2969384a873a27387538453b2539243a37232406420a9b860a85387a29642b59384537474835483a873875384539243a072a0713240a9b85387b296a296 box13172_10_gram7_run32_eq (box13172_10_gram7_run64_eq))

def box13172_10_gram7 : Tree 12 := .close 74 0x32a7a29672b5b7a49243a96274323240a9b892a642a6a2969384a873a27387538453b2539243a37232406420a9b860a85387a29642b59384537474835483a873875384539243a072a0713240a9b85387b296a29642b59384537454837183a87387538453924381433240a9b8b29642b5938453745483a873875384539243427053a8b2969286a574537482545483847370434031
private theorem box13172_10_gram7_checked : box13172_10_gram7.checkToFrom row13172Orientation.signs (fun _ => false) box13172_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box13172_10_gram7_run (by decide +kernel)

def box13172_10_gram5 : Tree 12 := .split 36 0x42b5537454b3b3a7b296928653748254b78354834271321093b8b3a893b6b38553745483a8738473875363b8b3a8b38553745483a87384732170873021307043407153a770a3a073 3 4 (45922341995587) box13172_10_gram6 box13172_10_gram7
private theorem box13172_10_gram5_checked : box13172_10_gram5.checkToFrom row13172Orientation.signs (fun _ => false) box13172_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box13172_10_gram5_run box13172_10_gram5_left_eq box13172_10_gram5_right_eq box13172_10_gram6_checked box13172_10_gram7_checked

def box13172_10_gram3 : Tree 12 := .split 2 0xa0b44031 3 10 (-165207202168276) box13172_10_gram4 box13172_10_gram5
private theorem box13172_10_gram3_checked : box13172_10_gram3.checkToFrom row13172Orientation.signs (fun _ => false) box13172_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box13172_10_gram3_run box13172_10_gram3_left_eq box13172_10_gram3_right_eq box13172_10_gram4_checked box13172_10_gram5_checked

private def box13172_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_10_gram2_right.bind (run row13172Orientation.signs 2 0xa0b44031))).map Grid.toRows)
private def box13172_10_gram8_run0 : Option (Grid 12) := box13172_10_gram8_run0Rows.map Grid.ofRows
private theorem box13172_10_gram8_run0_eq : (box13172_10_gram2_right.bind (run row13172Orientation.signs 2 0xa0b44031)) = box13172_10_gram8_run0 := by decide +kernel

private theorem box13172_10_gram8_run : box13172_10_gram2_right.bind (run row13172Orientation.signs 2 0xa0b44031) = box13172_10_gram8_run0 :=
  box13172_10_gram8_run0_eq

private def box13172_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_10_gram8_run0 0 0 3 10 (-156762525064393) false).map Grid.toRows)
private def box13172_10_gram8_left : Option (Grid 12) := box13172_10_gram8_leftRows.map Grid.ofRows
private theorem box13172_10_gram8_left_eq : splitChild? row13172Orientation.signs box13172_10_gram8_run0 0 0 3 10 (-156762525064393) false = box13172_10_gram8_left := by decide +kernel

private def box13172_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_10_gram8_run0 0 0 3 10 (-156762525064393) true).map Grid.toRows)
private def box13172_10_gram8_right : Option (Grid 12) := box13172_10_gram8_rightRows.map Grid.ofRows
private theorem box13172_10_gram8_right_eq : splitChild? row13172Orientation.signs box13172_10_gram8_run0 0 0 3 10 (-156762525064393) true = box13172_10_gram8_right := by decide +kernel

private def box13172_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_10_gram8_left.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_10_gram9_run0 : Option (Grid 12) := box13172_10_gram9_run0Rows.map Grid.ofRows
private theorem box13172_10_gram9_run0_eq : (box13172_10_gram8_left.bind (run row13172Orientation.signs 1 0xa043)) = box13172_10_gram9_run0 := by decide +kernel

private theorem box13172_10_gram9_run : box13172_10_gram8_left.bind (run row13172Orientation.signs 1 0xa043) = box13172_10_gram9_run0 :=
  box13172_10_gram9_run0_eq

def box13172_10_gram9 : Tree 12 := .close 1 0xa043
private theorem box13172_10_gram9_checked : box13172_10_gram9.checkToFrom row13172Orientation.signs (fun _ => false) box13172_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box13172_10_gram9_run (by decide +kernel)

private def box13172_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_10_gram8_right.bind (run row13172Orientation.signs 4 0x8740847070a3a043))).map Grid.toRows)
private def box13172_10_gram10_run0 : Option (Grid 12) := box13172_10_gram10_run0Rows.map Grid.ofRows
private theorem box13172_10_gram10_run0_eq : (box13172_10_gram8_right.bind (run row13172Orientation.signs 4 0x8740847070a3a043)) = box13172_10_gram10_run0 := by decide +kernel

private theorem box13172_10_gram10_run : box13172_10_gram8_right.bind (run row13172Orientation.signs 4 0x8740847070a3a043) = box13172_10_gram10_run0 :=
  box13172_10_gram10_run0_eq

private def box13172_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_10_gram10_run0 0 0 3 4 (88955588258262) false).map Grid.toRows)
private def box13172_10_gram10_left : Option (Grid 12) := box13172_10_gram10_leftRows.map Grid.ofRows
private theorem box13172_10_gram10_left_eq : splitChild? row13172Orientation.signs box13172_10_gram10_run0 0 0 3 4 (88955588258262) false = box13172_10_gram10_left := by decide +kernel

private def box13172_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_10_gram10_run0 0 0 3 4 (88955588258262) true).map Grid.toRows)
private def box13172_10_gram10_right : Option (Grid 12) := box13172_10_gram10_rightRows.map Grid.ofRows
private theorem box13172_10_gram10_right_eq : splitChild? row13172Orientation.signs box13172_10_gram10_run0 0 0 3 4 (88955588258262) true = box13172_10_gram10_right := by decide +kernel

private def box13172_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_10_gram10_left.bind (run row13172Orientation.signs 32 0x978397434392934242709740324092a642a6a2969783a273875392439062704232406420a9b842b55374a8b354b3b3a7b296b783875392439043324093b8b3a842b55374a8b3548360a8b3a7b2969286537482545483a8738473b741b341427032708740b14090b860b853a7b0a4a57454838473704390414031))).map Grid.toRows)
private def box13172_10_gram11_run0 : Option (Grid 12) := box13172_10_gram11_run0Rows.map Grid.ofRows
private theorem box13172_10_gram11_run0_eq : (box13172_10_gram10_left.bind (run row13172Orientation.signs 32 0x978397434392934242709740324092a642a6a2969783a273875392439062704232406420a9b842b55374a8b354b3b3a7b296b783875392439043324093b8b3a842b55374a8b3548360a8b3a7b2969286537482545483a8738473b741b341427032708740b14090b860b853a7b0a4a57454838473704390414031)) = box13172_10_gram11_run0 := by decide +kernel

private def box13172_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_10_gram11_run0.bind (run row13172Orientation.signs 29 0x978397434392934242709740324092a642a6a2969783a273875392439062704232406420a9b842b55374a8b354b3b3a7b296b783875392439043))).map Grid.toRows)
private def box13172_10_gram11_run32 : Option (Grid 12) := box13172_10_gram11_run32Rows.map Grid.ofRows
private theorem box13172_10_gram11_run32_eq : (box13172_10_gram11_run0.bind (run row13172Orientation.signs 29 0x978397434392934242709740324092a642a6a2969783a273875392439062704232406420a9b842b55374a8b354b3b3a7b296b783875392439043)) = box13172_10_gram11_run32 := by decide +kernel

private theorem box13172_10_gram11_run : box13172_10_gram10_left.bind (run row13172Orientation.signs 61 0x978397434392934242709740324092a642a6a2969783a273875392439062704232406420a9b842b55374a8b354b3b3a7b296b783875392439043324093b8b3a842b55374a8b3548360a8b3a7b2969286537482545483a8738473b741b341427032708740b14090b860b853a7b0a4a57454838473704390414031) = box13172_10_gram11_run32 :=
  run_from_eq row13172Orientation.signs 32 29 0x978397434392934242709740324092a642a6a2969783a273875392439062704232406420a9b842b55374a8b354b3b3a7b296b783875392439043324093b8b3a842b55374a8b3548360a8b3a7b2969286537482545483a8738473b741b341427032708740b14090b860b853a7b0a4a57454838473704390414031 box13172_10_gram11_run0_eq (box13172_10_gram11_run32_eq)

def box13172_10_gram11 : Tree 12 := .close 61 0x978397434392934242709740324092a642a6a2969783a273875392439062704232406420a9b842b55374a8b354b3b3a7b296b783875392439043324093b8b3a842b55374a8b3548360a8b3a7b2969286537482545483a8738473b741b341427032708740b14090b860b853a7b0a4a57454838473704390414031
private theorem box13172_10_gram11_checked : box13172_10_gram11.checkToFrom row13172Orientation.signs (fun _ => false) box13172_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box13172_10_gram11_run (by decide +kernel)

private def box13172_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_10_gram10_right.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_10_gram12_run0 : Option (Grid 12) := box13172_10_gram12_run0Rows.map Grid.ofRows
private theorem box13172_10_gram12_run0_eq : (box13172_10_gram10_right.bind (run row13172Orientation.signs 1 0xa043)) = box13172_10_gram12_run0 := by decide +kernel

private theorem box13172_10_gram12_run : box13172_10_gram10_right.bind (run row13172Orientation.signs 1 0xa043) = box13172_10_gram12_run0 :=
  box13172_10_gram12_run0_eq

def box13172_10_gram12 : Tree 12 := .close 1 0xa043
private theorem box13172_10_gram12_checked : box13172_10_gram12.checkToFrom row13172Orientation.signs (fun _ => false) box13172_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box13172_10_gram12_run (by decide +kernel)

def box13172_10_gram10 : Tree 12 := .split 4 0x8740847070a3a043 3 4 (88955588258262) box13172_10_gram11 box13172_10_gram12
private theorem box13172_10_gram10_checked : box13172_10_gram10.checkToFrom row13172Orientation.signs (fun _ => false) box13172_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box13172_10_gram10_run box13172_10_gram10_left_eq box13172_10_gram10_right_eq box13172_10_gram11_checked box13172_10_gram12_checked

def box13172_10_gram8 : Tree 12 := .split 2 0xa0b44031 3 10 (-156762525064393) box13172_10_gram9 box13172_10_gram10
private theorem box13172_10_gram8_checked : box13172_10_gram8.checkToFrom row13172Orientation.signs (fun _ => false) box13172_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box13172_10_gram8_run box13172_10_gram8_left_eq box13172_10_gram8_right_eq box13172_10_gram9_checked box13172_10_gram10_checked

def box13172_10_gram2 : Tree 12 := .split 2 0x875353a7 3 4 (67438965126925) box13172_10_gram3 box13172_10_gram8
theorem box13172_10_gram2_checked : box13172_10_gram2.checkToFrom row13172Orientation.signs (fun _ => false) box13172_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box13172_10_gram2_run box13172_10_gram2_left_eq box13172_10_gram2_right_eq box13172_10_gram3_checked box13172_10_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
