module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box01.Bounds

/-! # Gram checks for row 27654 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram0_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
private def box27654_1_gram1_run0 : Option (Grid 12) := box27654_1_gram1_run0Rows.map Grid.ofRows
private theorem box27654_1_gram1_run0_eq : (box27654_1_gram0_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_1_gram1_run0 := by decide +kernel

private theorem box27654_1_gram1_run : box27654_1_gram0_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_1_gram1_run0 :=
  box27654_1_gram1_run0_eq

private def box27654_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram1_run0 0 0 1 7 (-101807177052908) false).map Grid.toRows)
private def box27654_1_gram1_left : Option (Grid 12) := box27654_1_gram1_leftRows.map Grid.ofRows
private theorem box27654_1_gram1_left_eq : splitChild? row27654Orientation.signs box27654_1_gram1_run0 0 0 1 7 (-101807177052908) false = box27654_1_gram1_left := by decide +kernel

private def box27654_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram1_run0 0 0 1 7 (-101807177052908) true).map Grid.toRows)
private def box27654_1_gram1_right : Option (Grid 12) := box27654_1_gram1_rightRows.map Grid.ofRows
private theorem box27654_1_gram1_right_eq : splitChild? row27654Orientation.signs box27654_1_gram1_run0 0 0 1 7 (-101807177052908) true = box27654_1_gram1_right := by decide +kernel

private def box27654_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram1_left.bind (run row27654Orientation.signs 2 0xa1759174))).map Grid.toRows)
private def box27654_1_gram2_run0 : Option (Grid 12) := box27654_1_gram2_run0Rows.map Grid.ofRows
private theorem box27654_1_gram2_run0_eq : (box27654_1_gram1_left.bind (run row27654Orientation.signs 2 0xa1759174)) = box27654_1_gram2_run0 := by decide +kernel

private theorem box27654_1_gram2_run : box27654_1_gram1_left.bind (run row27654Orientation.signs 2 0xa1759174) = box27654_1_gram2_run0 :=
  box27654_1_gram2_run0_eq

private def box27654_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram2_run0 0 0 0 7 (62142239410324) false).map Grid.toRows)
private def box27654_1_gram2_left : Option (Grid 12) := box27654_1_gram2_leftRows.map Grid.ofRows
private theorem box27654_1_gram2_left_eq : splitChild? row27654Orientation.signs box27654_1_gram2_run0 0 0 0 7 (62142239410324) false = box27654_1_gram2_left := by decide +kernel

private def box27654_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram2_run0 0 0 0 7 (62142239410324) true).map Grid.toRows)
private def box27654_1_gram2_right : Option (Grid 12) := box27654_1_gram2_rightRows.map Grid.ofRows
private theorem box27654_1_gram2_right_eq : splitChild? row27654Orientation.signs box27654_1_gram2_run0 0 0 0 7 (62142239410324) true = box27654_1_gram2_right := by decide +kernel

private def box27654_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram2_left.bind (run row27654Orientation.signs 22 0xb084b074b0827082807282a1a281a251879084902180987087202197a17584938072a7908790987097408720))).map Grid.toRows)
private def box27654_1_gram3_run0 : Option (Grid 12) := box27654_1_gram3_run0Rows.map Grid.ofRows
private theorem box27654_1_gram3_run0_eq : (box27654_1_gram2_left.bind (run row27654Orientation.signs 22 0xb084b074b0827082807282a1a281a251879084902180987087202197a17584938072a7908790987097408720)) = box27654_1_gram3_run0 := by decide +kernel

private theorem box27654_1_gram3_run : box27654_1_gram2_left.bind (run row27654Orientation.signs 22 0xb084b074b0827082807282a1a281a251879084902180987087202197a17584938072a7908790987097408720) = box27654_1_gram3_run0 :=
  box27654_1_gram3_run0_eq

def box27654_1_gram3 : Tree 12 := .close 22 0xb084b074b0827082807282a1a281a251879084902180987087202197a17584938072a7908790987097408720
private theorem box27654_1_gram3_checked : box27654_1_gram3.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27654_1_gram3_run (by decide +kernel)

private theorem box27654_1_gram4_run : box27654_1_gram2_right.bind (run row27654Orientation.signs 0 0x0) = box27654_1_gram2_right :=
  run_from_zero row27654Orientation.signs 0 box27654_1_gram2_right

private def box27654_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram2_right 0 0 1 7 (-145370398464542) false).map Grid.toRows)
private def box27654_1_gram4_left : Option (Grid 12) := box27654_1_gram4_leftRows.map Grid.ofRows
private theorem box27654_1_gram4_left_eq : splitChild? row27654Orientation.signs box27654_1_gram2_right 0 0 1 7 (-145370398464542) false = box27654_1_gram4_left := by decide +kernel

private def box27654_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram2_right 0 0 1 7 (-145370398464542) true).map Grid.toRows)
private def box27654_1_gram4_right : Option (Grid 12) := box27654_1_gram4_rightRows.map Grid.ofRows
private theorem box27654_1_gram4_right_eq : splitChild? row27654Orientation.signs box27654_1_gram2_right 0 0 1 7 (-145370398464542) true = box27654_1_gram4_right := by decide +kernel

private def box27654_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram4_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_1_gram5_run0 : Option (Grid 12) := box27654_1_gram5_run0Rows.map Grid.ofRows
private theorem box27654_1_gram5_run0_eq : (box27654_1_gram4_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_1_gram5_run0 := by decide +kernel

private theorem box27654_1_gram5_run : box27654_1_gram4_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_1_gram5_run0 :=
  box27654_1_gram5_run0_eq

def box27654_1_gram5 : Tree 12 := .close 1 0x7210
private theorem box27654_1_gram5_checked : box27654_1_gram5.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27654_1_gram5_run (by decide +kernel)

private def box27654_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram4_right.bind (run row27654Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27654_1_gram6_run0 : Option (Grid 12) := box27654_1_gram6_run0Rows.map Grid.ofRows
private theorem box27654_1_gram6_run0_eq : (box27654_1_gram4_right.bind (run row27654Orientation.signs 2 0x95415471)) = box27654_1_gram6_run0 := by decide +kernel

private theorem box27654_1_gram6_run : box27654_1_gram4_right.bind (run row27654Orientation.signs 2 0x95415471) = box27654_1_gram6_run0 :=
  box27654_1_gram6_run0_eq

private def box27654_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram6_run0 0 0 0 7 (85872992000666) false).map Grid.toRows)
private def box27654_1_gram6_left : Option (Grid 12) := box27654_1_gram6_leftRows.map Grid.ofRows
private theorem box27654_1_gram6_left_eq : splitChild? row27654Orientation.signs box27654_1_gram6_run0 0 0 0 7 (85872992000666) false = box27654_1_gram6_left := by decide +kernel

private def box27654_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram6_run0 0 0 0 7 (85872992000666) true).map Grid.toRows)
private def box27654_1_gram6_right : Option (Grid 12) := box27654_1_gram6_rightRows.map Grid.ofRows
private theorem box27654_1_gram6_right_eq : splitChild? row27654Orientation.signs box27654_1_gram6_run0 0 0 0 7 (85872992000666) true = box27654_1_gram6_right := by decide +kernel

private def box27654_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram6_left.bind (run row27654Orientation.signs 32 0x854154808450854085b78175807250818721879084909870b540854085b721b7b175b0728072872150218790849021809870b540b287b0728072b0718721502187902180b287b175807287909870b5408720b07280728790b2878493807287909870807287909870435080728721502121709740))).map Grid.toRows)
private def box27654_1_gram7_run0 : Option (Grid 12) := box27654_1_gram7_run0Rows.map Grid.ofRows
private theorem box27654_1_gram7_run0_eq : (box27654_1_gram6_left.bind (run row27654Orientation.signs 32 0x854154808450854085b78175807250818721879084909870b540854085b721b7b175b0728072872150218790849021809870b540b287b0728072b0718721502187902180b287b175807287909870b5408720b07280728790b2878493807287909870807287909870435080728721502121709740)) = box27654_1_gram7_run0 := by decide +kernel

private def box27654_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram7_run0.bind (run row27654Orientation.signs 26 0x854154808450854085b78175807250818721879084909870b540854085b721b7b175b0728072872150218790849021809870b540))).map Grid.toRows)
private def box27654_1_gram7_run32 : Option (Grid 12) := box27654_1_gram7_run32Rows.map Grid.ofRows
private theorem box27654_1_gram7_run32_eq : (box27654_1_gram7_run0.bind (run row27654Orientation.signs 26 0x854154808450854085b78175807250818721879084909870b540854085b721b7b175b0728072872150218790849021809870b540)) = box27654_1_gram7_run32 := by decide +kernel

private theorem box27654_1_gram7_run : box27654_1_gram6_left.bind (run row27654Orientation.signs 58 0x854154808450854085b78175807250818721879084909870b540854085b721b7b175b0728072872150218790849021809870b540b287b0728072b0718721502187902180b287b175807287909870b5408720b07280728790b2878493807287909870807287909870435080728721502121709740) = box27654_1_gram7_run32 :=
  run_from_eq row27654Orientation.signs 32 26 0x854154808450854085b78175807250818721879084909870b540854085b721b7b175b0728072872150218790849021809870b540b287b0728072b0718721502187902180b287b175807287909870b5408720b07280728790b2878493807287909870807287909870435080728721502121709740 box27654_1_gram7_run0_eq (box27654_1_gram7_run32_eq)

def box27654_1_gram7 : Tree 12 := .close 58 0x854154808450854085b78175807250818721879084909870b540854085b721b7b175b0728072872150218790849021809870b540b287b0728072b0718721502187902180b287b175807287909870b5408720b07280728790b2878493807287909870807287909870435080728721502121709740
private theorem box27654_1_gram7_checked : box27654_1_gram7.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box27654_1_gram7_run (by decide +kernel)

private def box27654_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram6_right.bind (run row27654Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27654_1_gram8_run0 : Option (Grid 12) := box27654_1_gram8_run0Rows.map Grid.ofRows
private theorem box27654_1_gram8_run0_eq : (box27654_1_gram6_right.bind (run row27654Orientation.signs 1 0x7310)) = box27654_1_gram8_run0 := by decide +kernel

private theorem box27654_1_gram8_run : box27654_1_gram6_right.bind (run row27654Orientation.signs 1 0x7310) = box27654_1_gram8_run0 :=
  box27654_1_gram8_run0_eq

private def box27654_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram8_run0 0 0 1 7 (-123588787758725) false).map Grid.toRows)
private def box27654_1_gram8_left : Option (Grid 12) := box27654_1_gram8_leftRows.map Grid.ofRows
private theorem box27654_1_gram8_left_eq : splitChild? row27654Orientation.signs box27654_1_gram8_run0 0 0 1 7 (-123588787758725) false = box27654_1_gram8_left := by decide +kernel

private def box27654_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram8_run0 0 0 1 7 (-123588787758725) true).map Grid.toRows)
private def box27654_1_gram8_right : Option (Grid 12) := box27654_1_gram8_rightRows.map Grid.ofRows
private theorem box27654_1_gram8_right_eq : splitChild? row27654Orientation.signs box27654_1_gram8_run0 0 0 1 7 (-123588787758725) true = box27654_1_gram8_right := by decide +kernel

private def box27654_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram8_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_1_gram9_run0 : Option (Grid 12) := box27654_1_gram9_run0Rows.map Grid.ofRows
private theorem box27654_1_gram9_run0_eq : (box27654_1_gram8_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_1_gram9_run0 := by decide +kernel

private theorem box27654_1_gram9_run : box27654_1_gram8_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_1_gram9_run0 :=
  box27654_1_gram9_run0_eq

def box27654_1_gram9 : Tree 12 := .close 1 0x7210
private theorem box27654_1_gram9_checked : box27654_1_gram9.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box27654_1_gram9_run (by decide +kernel)

private def box27654_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram8_right.bind (run row27654Orientation.signs 30 0xb287b175b072b352b532b281872121b7b287b175b172b5328721327021b7b175b352b53273415341327043509540a451734150414350547150719741))).map Grid.toRows)
private def box27654_1_gram10_run0 : Option (Grid 12) := box27654_1_gram10_run0Rows.map Grid.ofRows
private theorem box27654_1_gram10_run0_eq : (box27654_1_gram8_right.bind (run row27654Orientation.signs 30 0xb287b175b072b352b532b281872121b7b287b175b172b5328721327021b7b175b352b53273415341327043509540a451734150414350547150719741)) = box27654_1_gram10_run0 := by decide +kernel

private theorem box27654_1_gram10_run : box27654_1_gram8_right.bind (run row27654Orientation.signs 30 0xb287b175b072b352b532b281872121b7b287b175b172b5328721327021b7b175b352b53273415341327043509540a451734150414350547150719741) = box27654_1_gram10_run0 :=
  box27654_1_gram10_run0_eq

private def box27654_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram10_run0 0 0 0 7 (97738368295837) false).map Grid.toRows)
private def box27654_1_gram10_left : Option (Grid 12) := box27654_1_gram10_leftRows.map Grid.ofRows
private theorem box27654_1_gram10_left_eq : splitChild? row27654Orientation.signs box27654_1_gram10_run0 0 0 0 7 (97738368295837) false = box27654_1_gram10_left := by decide +kernel

private def box27654_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram10_run0 0 0 0 7 (97738368295837) true).map Grid.toRows)
private def box27654_1_gram10_right : Option (Grid 12) := box27654_1_gram10_rightRows.map Grid.ofRows
private theorem box27654_1_gram10_right_eq : splitChild? row27654Orientation.signs box27654_1_gram10_run0 0 0 0 7 (97738368295837) true = box27654_1_gram10_right := by decide +kernel

private def box27654_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram10_left.bind (run row27654Orientation.signs 32 0x95829562985285329251325095ba85ba65bab6a950a991b8b175a0b4b983a8b2b072b352b2819870b170b940b540b0a921b7b287a095b175a094b983b0728072b352b532b281a451872187909870b17021b7a097b287b175a175b974b0728072b352b532b2818721a79092703270b170217097407310))).map Grid.toRows)
private def box27654_1_gram11_run0 : Option (Grid 12) := box27654_1_gram11_run0Rows.map Grid.ofRows
private theorem box27654_1_gram11_run0_eq : (box27654_1_gram10_left.bind (run row27654Orientation.signs 32 0x95829562985285329251325095ba85ba65bab6a950a991b8b175a0b4b983a8b2b072b352b2819870b170b940b540b0a921b7b287a095b175a094b983b0728072b352b532b281a451872187909870b17021b7a097b287b175a175b974b0728072b352b532b2818721a79092703270b170217097407310)) = box27654_1_gram11_run0 := by decide +kernel

private def box27654_1_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram11_run0.bind (run row27654Orientation.signs 27 0x95829562985285329251325095ba85ba65bab6a950a991b8b175a0b4b983a8b2b072b352b2819870b170b940b540b0a921b7b287a095))).map Grid.toRows)
private def box27654_1_gram11_run32 : Option (Grid 12) := box27654_1_gram11_run32Rows.map Grid.ofRows
private theorem box27654_1_gram11_run32_eq : (box27654_1_gram11_run0.bind (run row27654Orientation.signs 27 0x95829562985285329251325095ba85ba65bab6a950a991b8b175a0b4b983a8b2b072b352b2819870b170b940b540b0a921b7b287a095)) = box27654_1_gram11_run32 := by decide +kernel

private theorem box27654_1_gram11_run : box27654_1_gram10_left.bind (run row27654Orientation.signs 59 0x95829562985285329251325095ba85ba65bab6a950a991b8b175a0b4b983a8b2b072b352b2819870b170b940b540b0a921b7b287a095b175a094b983b0728072b352b532b281a451872187909870b17021b7a097b287b175a175b974b0728072b352b532b2818721a79092703270b170217097407310) = box27654_1_gram11_run32 :=
  run_from_eq row27654Orientation.signs 32 27 0x95829562985285329251325095ba85ba65bab6a950a991b8b175a0b4b983a8b2b072b352b2819870b170b940b540b0a921b7b287a095b175a094b983b0728072b352b532b281a451872187909870b17021b7a097b287b175a175b974b0728072b352b532b2818721a79092703270b170217097407310 box27654_1_gram11_run0_eq (box27654_1_gram11_run32_eq)

def box27654_1_gram11 : Tree 12 := .close 59 0x95829562985285329251325095ba85ba65bab6a950a991b8b175a0b4b983a8b2b072b352b2819870b170b940b540b0a921b7b287a095b175a094b983b0728072b352b532b281a451872187909870b17021b7a097b287b175a175b974b0728072b352b532b2818721a79092703270b170217097407310
private theorem box27654_1_gram11_checked : box27654_1_gram11.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box27654_1_gram11_run (by decide +kernel)

private def box27654_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram10_right.bind (run row27654Orientation.signs 32 0x741040a990a5a475a0b4b094b98398528532a790987085baa495b375a0b49253a8b2b072b532b2817341534143509540a097b287b175b974b352b532b281507187213270b170217097407310))).map Grid.toRows)
private def box27654_1_gram12_run0 : Option (Grid 12) := box27654_1_gram12_run0Rows.map Grid.ofRows
private theorem box27654_1_gram12_run0_eq : (box27654_1_gram10_right.bind (run row27654Orientation.signs 32 0x741040a990a5a475a0b4b094b98398528532a790987085baa495b375a0b49253a8b2b072b532b2817341534143509540a097b287b175b974b352b532b281507187213270b170217097407310)) = box27654_1_gram12_run0 := by decide +kernel

private def box27654_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram12_run0.bind (run row27654Orientation.signs 6 0x741040a990a5a475a0b4b094))).map Grid.toRows)
private def box27654_1_gram12_run32 : Option (Grid 12) := box27654_1_gram12_run32Rows.map Grid.ofRows
private theorem box27654_1_gram12_run32_eq : (box27654_1_gram12_run0.bind (run row27654Orientation.signs 6 0x741040a990a5a475a0b4b094)) = box27654_1_gram12_run32 := by decide +kernel

private theorem box27654_1_gram12_run : box27654_1_gram10_right.bind (run row27654Orientation.signs 38 0x741040a990a5a475a0b4b094b98398528532a790987085baa495b375a0b49253a8b2b072b532b2817341534143509540a097b287b175b974b352b532b281507187213270b170217097407310) = box27654_1_gram12_run32 :=
  run_from_eq row27654Orientation.signs 32 6 0x741040a990a5a475a0b4b094b98398528532a790987085baa495b375a0b49253a8b2b072b532b2817341534143509540a097b287b175b974b352b532b281507187213270b170217097407310 box27654_1_gram12_run0_eq (box27654_1_gram12_run32_eq)

def box27654_1_gram12 : Tree 12 := .close 38 0x741040a990a5a475a0b4b094b98398528532a790987085baa495b375a0b49253a8b2b072b532b2817341534143509540a097b287b175b974b352b532b281507187213270b170217097407310
private theorem box27654_1_gram12_checked : box27654_1_gram12.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box27654_1_gram12_run (by decide +kernel)

def box27654_1_gram10 : Tree 12 := .split 30 0xb287b175b072b352b532b281872121b7b287b175b172b5328721327021b7b175b352b53273415341327043509540a451734150414350547150719741 0 7 (97738368295837) box27654_1_gram11 box27654_1_gram12
private theorem box27654_1_gram10_checked : box27654_1_gram10.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box27654_1_gram10_run box27654_1_gram10_left_eq box27654_1_gram10_right_eq box27654_1_gram11_checked box27654_1_gram12_checked

def box27654_1_gram8 : Tree 12 := .split 1 0x7310 1 7 (-123588787758725) box27654_1_gram9 box27654_1_gram10
private theorem box27654_1_gram8_checked : box27654_1_gram8.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box27654_1_gram8_run box27654_1_gram8_left_eq box27654_1_gram8_right_eq box27654_1_gram9_checked box27654_1_gram10_checked

def box27654_1_gram6 : Tree 12 := .split 2 0x95415471 0 7 (85872992000666) box27654_1_gram7 box27654_1_gram8
private theorem box27654_1_gram6_checked : box27654_1_gram6.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box27654_1_gram6_run box27654_1_gram6_left_eq box27654_1_gram6_right_eq box27654_1_gram7_checked box27654_1_gram8_checked

def box27654_1_gram4 : Tree 12 := .split 0 0x0 1 7 (-145370398464542) box27654_1_gram5 box27654_1_gram6
private theorem box27654_1_gram4_checked : box27654_1_gram4.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27654_1_gram4_run box27654_1_gram4_left_eq box27654_1_gram4_right_eq box27654_1_gram5_checked box27654_1_gram6_checked

def box27654_1_gram2 : Tree 12 := .split 2 0xa1759174 0 7 (62142239410324) box27654_1_gram3 box27654_1_gram4
private theorem box27654_1_gram2_checked : box27654_1_gram2.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27654_1_gram2_run box27654_1_gram2_left_eq box27654_1_gram2_right_eq box27654_1_gram3_checked box27654_1_gram4_checked

private def box27654_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram1_right.bind (run row27654Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27654_1_gram13_run0 : Option (Grid 12) := box27654_1_gram13_run0Rows.map Grid.ofRows
private theorem box27654_1_gram13_run0_eq : (box27654_1_gram1_right.bind (run row27654Orientation.signs 2 0x95415471)) = box27654_1_gram13_run0 := by decide +kernel

private theorem box27654_1_gram13_run : box27654_1_gram1_right.bind (run row27654Orientation.signs 2 0x95415471) = box27654_1_gram13_run0 :=
  box27654_1_gram13_run0_eq

private def box27654_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram13_run0 0 0 0 7 (62142239410324) false).map Grid.toRows)
private def box27654_1_gram13_left : Option (Grid 12) := box27654_1_gram13_leftRows.map Grid.ofRows
private theorem box27654_1_gram13_left_eq : splitChild? row27654Orientation.signs box27654_1_gram13_run0 0 0 0 7 (62142239410324) false = box27654_1_gram13_left := by decide +kernel

private def box27654_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram13_run0 0 0 0 7 (62142239410324) true).map Grid.toRows)
private def box27654_1_gram13_right : Option (Grid 12) := box27654_1_gram13_rightRows.map Grid.ofRows
private theorem box27654_1_gram13_right_eq : splitChild? row27654Orientation.signs box27654_1_gram13_run0 0 0 0 7 (62142239410324) true = box27654_1_gram13_right := by decide +kernel

private def box27654_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram13_left.bind (run row27654Orientation.signs 15 0xb084b0727081408180718490847087208710807287908490987097408720))).map Grid.toRows)
private def box27654_1_gram14_run0 : Option (Grid 12) := box27654_1_gram14_run0Rows.map Grid.ofRows
private theorem box27654_1_gram14_run0_eq : (box27654_1_gram13_left.bind (run row27654Orientation.signs 15 0xb084b0727081408180718490847087208710807287908490987097408720)) = box27654_1_gram14_run0 := by decide +kernel

private theorem box27654_1_gram14_run : box27654_1_gram13_left.bind (run row27654Orientation.signs 15 0xb084b0727081408180718490847087208710807287908490987097408720) = box27654_1_gram14_run0 :=
  box27654_1_gram14_run0_eq

def box27654_1_gram14 : Tree 12 := .close 15 0xb084b0727081408180718490847087208710807287908490987097408720
private theorem box27654_1_gram14_checked : box27654_1_gram14.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box27654_1_gram14_run (by decide +kernel)

private theorem box27654_1_gram15_run : box27654_1_gram13_right.bind (run row27654Orientation.signs 0 0x0) = box27654_1_gram13_right :=
  run_from_zero row27654Orientation.signs 0 box27654_1_gram13_right

private def box27654_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram13_right 0 0 1 7 (-58243955641274) false).map Grid.toRows)
private def box27654_1_gram15_left : Option (Grid 12) := box27654_1_gram15_leftRows.map Grid.ofRows
private theorem box27654_1_gram15_left_eq : splitChild? row27654Orientation.signs box27654_1_gram13_right 0 0 1 7 (-58243955641274) false = box27654_1_gram15_left := by decide +kernel

private def box27654_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram13_right 0 0 1 7 (-58243955641274) true).map Grid.toRows)
private def box27654_1_gram15_right : Option (Grid 12) := box27654_1_gram15_rightRows.map Grid.ofRows
private theorem box27654_1_gram15_right_eq : splitChild? row27654Orientation.signs box27654_1_gram13_right 0 0 1 7 (-58243955641274) true = box27654_1_gram15_right := by decide +kernel

private theorem box27654_1_gram16_run : box27654_1_gram15_left.bind (run row27654Orientation.signs 0 0x0) = box27654_1_gram15_left :=
  run_from_zero row27654Orientation.signs 0 box27654_1_gram15_left

private def box27654_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram15_left 0 0 0 7 (85872992000666) false).map Grid.toRows)
private def box27654_1_gram16_left : Option (Grid 12) := box27654_1_gram16_leftRows.map Grid.ofRows
private theorem box27654_1_gram16_left_eq : splitChild? row27654Orientation.signs box27654_1_gram15_left 0 0 0 7 (85872992000666) false = box27654_1_gram16_left := by decide +kernel

private def box27654_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram15_left 0 0 0 7 (85872992000666) true).map Grid.toRows)
private def box27654_1_gram16_right : Option (Grid 12) := box27654_1_gram16_rightRows.map Grid.ofRows
private theorem box27654_1_gram16_right_eq : splitChild? row27654Orientation.signs box27654_1_gram15_left 0 0 0 7 (85872992000666) true = box27654_1_gram16_right := by decide +kernel

private def box27654_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram16_left.bind (run row27654Orientation.signs 32 0x80b7b094b983b0728072b352b532b2815321879021303210b175b572b1722130b28780728790987032708720731073b88072b35287903280b287807287908072987197408720))).map Grid.toRows)
private def box27654_1_gram17_run0 : Option (Grid 12) := box27654_1_gram17_run0Rows.map Grid.ofRows
private theorem box27654_1_gram17_run0_eq : (box27654_1_gram16_left.bind (run row27654Orientation.signs 32 0x80b7b094b983b0728072b352b532b2815321879021303210b175b572b1722130b28780728790987032708720731073b88072b35287903280b287807287908072987197408720)) = box27654_1_gram17_run0 := by decide +kernel

private def box27654_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram17_run0.bind (run row27654Orientation.signs 3 0x80b7b094b983))).map Grid.toRows)
private def box27654_1_gram17_run32 : Option (Grid 12) := box27654_1_gram17_run32Rows.map Grid.ofRows
private theorem box27654_1_gram17_run32_eq : (box27654_1_gram17_run0.bind (run row27654Orientation.signs 3 0x80b7b094b983)) = box27654_1_gram17_run32 := by decide +kernel

private theorem box27654_1_gram17_run : box27654_1_gram16_left.bind (run row27654Orientation.signs 35 0x80b7b094b983b0728072b352b532b2815321879021303210b175b572b1722130b28780728790987032708720731073b88072b35287903280b287807287908072987197408720) = box27654_1_gram17_run32 :=
  run_from_eq row27654Orientation.signs 32 3 0x80b7b094b983b0728072b352b532b2815321879021303210b175b572b1722130b28780728790987032708720731073b88072b35287903280b287807287908072987197408720 box27654_1_gram17_run0_eq (box27654_1_gram17_run32_eq)

def box27654_1_gram17 : Tree 12 := .close 35 0x80b7b094b983b0728072b352b532b2815321879021303210b175b572b1722130b28780728790987032708720731073b88072b35287903280b287807287908072987197408720
private theorem box27654_1_gram17_checked : box27654_1_gram17.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box27654_1_gram17_run (by decide +kernel)

private theorem box27654_1_gram18_run : box27654_1_gram16_right.bind (run row27654Orientation.signs 0 0x0) = box27654_1_gram16_right :=
  run_from_zero row27654Orientation.signs 0 box27654_1_gram16_right

private def box27654_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram16_right 0 0 1 7 (-80025566347091) false).map Grid.toRows)
private def box27654_1_gram18_left : Option (Grid 12) := box27654_1_gram18_leftRows.map Grid.ofRows
private theorem box27654_1_gram18_left_eq : splitChild? row27654Orientation.signs box27654_1_gram16_right 0 0 1 7 (-80025566347091) false = box27654_1_gram18_left := by decide +kernel

private def box27654_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram16_right 0 0 1 7 (-80025566347091) true).map Grid.toRows)
private def box27654_1_gram18_right : Option (Grid 12) := box27654_1_gram18_rightRows.map Grid.ofRows
private theorem box27654_1_gram18_right_eq : splitChild? row27654Orientation.signs box27654_1_gram16_right 0 0 1 7 (-80025566347091) true = box27654_1_gram18_right := by decide +kernel

private def box27654_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram18_left.bind (run row27654Orientation.signs 2 0x54715071))).map Grid.toRows)
private def box27654_1_gram19_run0 : Option (Grid 12) := box27654_1_gram19_run0Rows.map Grid.ofRows
private theorem box27654_1_gram19_run0_eq : (box27654_1_gram18_left.bind (run row27654Orientation.signs 2 0x54715071)) = box27654_1_gram19_run0 := by decide +kernel

private theorem box27654_1_gram19_run : box27654_1_gram18_left.bind (run row27654Orientation.signs 2 0x54715071) = box27654_1_gram19_run0 :=
  box27654_1_gram19_run0_eq

private def box27654_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram19_run0 0 0 0 7 (97738368295837) false).map Grid.toRows)
private def box27654_1_gram19_left : Option (Grid 12) := box27654_1_gram19_leftRows.map Grid.ofRows
private theorem box27654_1_gram19_left_eq : splitChild? row27654Orientation.signs box27654_1_gram19_run0 0 0 0 7 (97738368295837) false = box27654_1_gram19_left := by decide +kernel

private def box27654_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram19_run0 0 0 0 7 (97738368295837) true).map Grid.toRows)
private def box27654_1_gram19_right : Option (Grid 12) := box27654_1_gram19_rightRows.map Grid.ofRows
private theorem box27654_1_gram19_right_eq : splitChild? row27654Orientation.signs box27654_1_gram19_run0 0 0 0 7 (97738368295837) true = box27654_1_gram19_right := by decide +kernel

private def box27654_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram19_left.bind (run row27654Orientation.signs 32 0x90b880b7b986b09480728790b9709870b6a9b0a980b7b986b094b0728072b28187909870b170b940b6a9b0a9b986b175807287909870b940b540b6a9b0a9b9868072987187218790b940b6a9b0a9a0952174b9838072b352987195418790427032709170b9404297a097b287b9749174b07280727341879043909870927097409540b074507480724071872121707310))).map Grid.toRows)
private def box27654_1_gram20_run0 : Option (Grid 12) := box27654_1_gram20_run0Rows.map Grid.ofRows
private theorem box27654_1_gram20_run0_eq : (box27654_1_gram19_left.bind (run row27654Orientation.signs 32 0x90b880b7b986b09480728790b9709870b6a9b0a980b7b986b094b0728072b28187909870b170b940b6a9b0a9b986b175807287909870b940b540b6a9b0a9b9868072987187218790b940b6a9b0a9a0952174b9838072b352987195418790427032709170b9404297a097b287b9749174b07280727341879043909870927097409540b074507480724071872121707310)) = box27654_1_gram20_run0 := by decide +kernel

private def box27654_1_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram20_run0.bind (run row27654Orientation.signs 32 0x90b880b7b986b09480728790b9709870b6a9b0a980b7b986b094b0728072b28187909870b170b940b6a9b0a9b986b175807287909870b940b540b6a9b0a9b9868072987187218790b940b6a9b0a9a095))).map Grid.toRows)
private def box27654_1_gram20_run32 : Option (Grid 12) := box27654_1_gram20_run32Rows.map Grid.ofRows
private theorem box27654_1_gram20_run32_eq : (box27654_1_gram20_run0.bind (run row27654Orientation.signs 32 0x90b880b7b986b09480728790b9709870b6a9b0a980b7b986b094b0728072b28187909870b170b940b6a9b0a9b986b175807287909870b940b540b6a9b0a9b9868072987187218790b940b6a9b0a9a095)) = box27654_1_gram20_run32 := by decide +kernel

private def box27654_1_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram20_run32.bind (run row27654Orientation.signs 8 0x90b880b7b986b09480728790b9709870))).map Grid.toRows)
private def box27654_1_gram20_run64 : Option (Grid 12) := box27654_1_gram20_run64Rows.map Grid.ofRows
private theorem box27654_1_gram20_run64_eq : (box27654_1_gram20_run32.bind (run row27654Orientation.signs 8 0x90b880b7b986b09480728790b9709870)) = box27654_1_gram20_run64 := by decide +kernel

private theorem box27654_1_gram20_run : box27654_1_gram19_left.bind (run row27654Orientation.signs 72 0x90b880b7b986b09480728790b9709870b6a9b0a980b7b986b094b0728072b28187909870b170b940b6a9b0a9b986b175807287909870b940b540b6a9b0a9b9868072987187218790b940b6a9b0a9a0952174b9838072b352987195418790427032709170b9404297a097b287b9749174b07280727341879043909870927097409540b074507480724071872121707310) = box27654_1_gram20_run64 :=
  run_from_eq row27654Orientation.signs 32 40 0x90b880b7b986b09480728790b9709870b6a9b0a980b7b986b094b0728072b28187909870b170b940b6a9b0a9b986b175807287909870b940b540b6a9b0a9b9868072987187218790b940b6a9b0a9a0952174b9838072b352987195418790427032709170b9404297a097b287b9749174b07280727341879043909870927097409540b074507480724071872121707310 box27654_1_gram20_run0_eq (run_from_eq row27654Orientation.signs 32 8 0x90b880b7b986b09480728790b9709870b6a9b0a980b7b986b094b0728072b28187909870b170b940b6a9b0a9b986b175807287909870b940b540b6a9b0a9b9868072987187218790b940b6a9b0a9a095 box27654_1_gram20_run32_eq (box27654_1_gram20_run64_eq))

def box27654_1_gram20 : Tree 12 := .close 72 0x90b880b7b986b09480728790b9709870b6a9b0a980b7b986b094b0728072b28187909870b170b940b6a9b0a9b986b175807287909870b940b540b6a9b0a9b9868072987187218790b940b6a9b0a9a0952174b9838072b352987195418790427032709170b9404297a097b287b9749174b07280727341879043909870927097409540b074507480724071872121707310
private theorem box27654_1_gram20_checked : box27654_1_gram20.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box27654_1_gram20_run (by decide +kernel)

private def box27654_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram19_right.bind (run row27654Orientation.signs 12 0xb072b35273414350b287507187213270b170217073207310))).map Grid.toRows)
private def box27654_1_gram21_run0 : Option (Grid 12) := box27654_1_gram21_run0Rows.map Grid.ofRows
private theorem box27654_1_gram21_run0_eq : (box27654_1_gram19_right.bind (run row27654Orientation.signs 12 0xb072b35273414350b287507187213270b170217073207310)) = box27654_1_gram21_run0 := by decide +kernel

private theorem box27654_1_gram21_run : box27654_1_gram19_right.bind (run row27654Orientation.signs 12 0xb072b35273414350b287507187213270b170217073207310) = box27654_1_gram21_run0 :=
  box27654_1_gram21_run0_eq

private def box27654_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram21_run0 0 0 1 7 (-90916371700000) false).map Grid.toRows)
private def box27654_1_gram21_left : Option (Grid 12) := box27654_1_gram21_leftRows.map Grid.ofRows
private theorem box27654_1_gram21_left_eq : splitChild? row27654Orientation.signs box27654_1_gram21_run0 0 0 1 7 (-90916371700000) false = box27654_1_gram21_left := by decide +kernel

private def box27654_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram21_run0 0 0 1 7 (-90916371700000) true).map Grid.toRows)
private def box27654_1_gram21_right : Option (Grid 12) := box27654_1_gram21_rightRows.map Grid.ofRows
private theorem box27654_1_gram21_right_eq : splitChild? row27654Orientation.signs box27654_1_gram21_run0 0 0 1 7 (-90916371700000) true = box27654_1_gram21_right := by decide +kernel

private def box27654_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram21_left.bind (run row27654Orientation.signs 32 0x7450541050a9a095a0b4b094b974b98390539852b352b532b281534192703270b170954085baa097b17592539053a8b2b072b532b28198714371a4517341534150413270435097409540b287b175b532547150719741734187213270b17021707310))).map Grid.toRows)
private def box27654_1_gram22_run0 : Option (Grid 12) := box27654_1_gram22_run0Rows.map Grid.ofRows
private theorem box27654_1_gram22_run0_eq : (box27654_1_gram21_left.bind (run row27654Orientation.signs 32 0x7450541050a9a095a0b4b094b974b98390539852b352b532b281534192703270b170954085baa097b17592539053a8b2b072b532b28198714371a4517341534150413270435097409540b287b175b532547150719741734187213270b17021707310)) = box27654_1_gram22_run0 := by decide +kernel

private def box27654_1_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram22_run0.bind (run row27654Orientation.signs 17 0x7450541050a9a095a0b4b094b974b98390539852b352b532b281534192703270b170))).map Grid.toRows)
private def box27654_1_gram22_run32 : Option (Grid 12) := box27654_1_gram22_run32Rows.map Grid.ofRows
private theorem box27654_1_gram22_run32_eq : (box27654_1_gram22_run0.bind (run row27654Orientation.signs 17 0x7450541050a9a095a0b4b094b974b98390539852b352b532b281534192703270b170)) = box27654_1_gram22_run32 := by decide +kernel

private theorem box27654_1_gram22_run : box27654_1_gram21_left.bind (run row27654Orientation.signs 49 0x7450541050a9a095a0b4b094b974b98390539852b352b532b281534192703270b170954085baa097b17592539053a8b2b072b532b28198714371a4517341534150413270435097409540b287b175b532547150719741734187213270b17021707310) = box27654_1_gram22_run32 :=
  run_from_eq row27654Orientation.signs 32 17 0x7450541050a9a095a0b4b094b974b98390539852b352b532b281534192703270b170954085baa097b17592539053a8b2b072b532b28198714371a4517341534150413270435097409540b287b175b532547150719741734187213270b17021707310 box27654_1_gram22_run0_eq (box27654_1_gram22_run32_eq)

def box27654_1_gram22 : Tree 12 := .close 49 0x7450541050a9a095a0b4b094b974b98390539852b352b532b281534192703270b170954085baa097b17592539053a8b2b072b532b28198714371a4517341534150413270435097409540b287b175b532547150719741734187213270b17021707310
private theorem box27654_1_gram22_checked : box27654_1_gram22.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box27654_1_gram22_run (by decide +kernel)

private def box27654_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram21_right.bind (run row27654Orientation.signs 30 0x90a5a095a0b4b08484938073b0728432b28198714371872132707310a097217473414270435042509740954091404310a475b1745074547150714071))).map Grid.toRows)
private def box27654_1_gram23_run0 : Option (Grid 12) := box27654_1_gram23_run0Rows.map Grid.ofRows
private theorem box27654_1_gram23_run0_eq : (box27654_1_gram21_right.bind (run row27654Orientation.signs 30 0x90a5a095a0b4b08484938073b0728432b28198714371872132707310a097217473414270435042509740954091404310a475b1745074547150714071)) = box27654_1_gram23_run0 := by decide +kernel

private theorem box27654_1_gram23_run : box27654_1_gram21_right.bind (run row27654Orientation.signs 30 0x90a5a095a0b4b08484938073b0728432b28198714371872132707310a097217473414270435042509740954091404310a475b1745074547150714071) = box27654_1_gram23_run0 :=
  box27654_1_gram23_run0_eq

def box27654_1_gram23 : Tree 12 := .close 30 0x90a5a095a0b4b08484938073b0728432b28198714371872132707310a097217473414270435042509740954091404310a475b1745074547150714071
private theorem box27654_1_gram23_checked : box27654_1_gram23.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box27654_1_gram23_run (by decide +kernel)

def box27654_1_gram21 : Tree 12 := .split 12 0xb072b35273414350b287507187213270b170217073207310 1 7 (-90916371700000) box27654_1_gram22 box27654_1_gram23
private theorem box27654_1_gram21_checked : box27654_1_gram21.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box27654_1_gram21_run box27654_1_gram21_left_eq box27654_1_gram21_right_eq box27654_1_gram22_checked box27654_1_gram23_checked

def box27654_1_gram19 : Tree 12 := .split 2 0x54715071 0 7 (97738368295837) box27654_1_gram20 box27654_1_gram21
private theorem box27654_1_gram19_checked : box27654_1_gram19.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box27654_1_gram19_run box27654_1_gram19_left_eq box27654_1_gram19_right_eq box27654_1_gram20_checked box27654_1_gram21_checked

private def box27654_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram18_right.bind (run row27654Orientation.signs 7 0xb974974097419140b17440717351))).map Grid.toRows)
private def box27654_1_gram24_run0 : Option (Grid 12) := box27654_1_gram24_run0Rows.map Grid.ofRows
private theorem box27654_1_gram24_run0_eq : (box27654_1_gram18_right.bind (run row27654Orientation.signs 7 0xb974974097419140b17440717351)) = box27654_1_gram24_run0 := by decide +kernel

private theorem box27654_1_gram24_run : box27654_1_gram18_right.bind (run row27654Orientation.signs 7 0xb974974097419140b17440717351) = box27654_1_gram24_run0 :=
  box27654_1_gram24_run0_eq

private def box27654_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram24_run0 0 0 0 7 (97738368295837) false).map Grid.toRows)
private def box27654_1_gram24_left : Option (Grid 12) := box27654_1_gram24_leftRows.map Grid.ofRows
private theorem box27654_1_gram24_left_eq : splitChild? row27654Orientation.signs box27654_1_gram24_run0 0 0 0 7 (97738368295837) false = box27654_1_gram24_left := by decide +kernel

private def box27654_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram24_run0 0 0 0 7 (97738368295837) true).map Grid.toRows)
private def box27654_1_gram24_right : Option (Grid 12) := box27654_1_gram24_rightRows.map Grid.ofRows
private theorem box27654_1_gram24_right_eq : splitChild? row27654Orientation.signs box27654_1_gram24_run0 0 0 0 7 (97738368295837) true = box27654_1_gram24_right := by decide +kernel

private def box27654_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram24_left.bind (run row27654Orientation.signs 14 0xb983b372b2819870b170b940974021308720b074b073807332707310))).map Grid.toRows)
private def box27654_1_gram25_run0 : Option (Grid 12) := box27654_1_gram25_run0Rows.map Grid.ofRows
private theorem box27654_1_gram25_run0_eq : (box27654_1_gram24_left.bind (run row27654Orientation.signs 14 0xb983b372b2819870b170b940974021308720b074b073807332707310)) = box27654_1_gram25_run0 := by decide +kernel

private theorem box27654_1_gram25_run : box27654_1_gram24_left.bind (run row27654Orientation.signs 14 0xb983b372b2819870b170b940974021308720b074b073807332707310) = box27654_1_gram25_run0 :=
  box27654_1_gram25_run0_eq

def box27654_1_gram25 : Tree 12 := .close 14 0xb983b372b2819870b170b940974021308720b074b073807332707310
private theorem box27654_1_gram25_checked : box27654_1_gram25.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram24_left = true :=
  Tree.checkToFrom_close_eq box27654_1_gram25_run (by decide +kernel)

private def box27654_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram24_right.bind (run row27654Orientation.signs 20 0xb094b983b073b372b28198703270731073b8b172b352872180212170321021744270429740719270))).map Grid.toRows)
private def box27654_1_gram26_run0 : Option (Grid 12) := box27654_1_gram26_run0Rows.map Grid.ofRows
private theorem box27654_1_gram26_run0_eq : (box27654_1_gram24_right.bind (run row27654Orientation.signs 20 0xb094b983b073b372b28198703270731073b8b172b352872180212170321021744270429740719270)) = box27654_1_gram26_run0 := by decide +kernel

private theorem box27654_1_gram26_run : box27654_1_gram24_right.bind (run row27654Orientation.signs 20 0xb094b983b073b372b28198703270731073b8b172b352872180212170321021744270429740719270) = box27654_1_gram26_run0 :=
  box27654_1_gram26_run0_eq

def box27654_1_gram26 : Tree 12 := .close 20 0xb094b983b073b372b28198703270731073b8b172b352872180212170321021744270429740719270
private theorem box27654_1_gram26_checked : box27654_1_gram26.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box27654_1_gram26_run (by decide +kernel)

def box27654_1_gram24 : Tree 12 := .split 7 0xb974974097419140b17440717351 0 7 (97738368295837) box27654_1_gram25 box27654_1_gram26
private theorem box27654_1_gram24_checked : box27654_1_gram24.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box27654_1_gram24_run box27654_1_gram24_left_eq box27654_1_gram24_right_eq box27654_1_gram25_checked box27654_1_gram26_checked

def box27654_1_gram18 : Tree 12 := .split 0 0x0 1 7 (-80025566347091) box27654_1_gram19 box27654_1_gram24
private theorem box27654_1_gram18_checked : box27654_1_gram18.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box27654_1_gram18_run box27654_1_gram18_left_eq box27654_1_gram18_right_eq box27654_1_gram19_checked box27654_1_gram24_checked

def box27654_1_gram16 : Tree 12 := .split 0 0x0 0 7 (85872992000666) box27654_1_gram17 box27654_1_gram18
private theorem box27654_1_gram16_checked : box27654_1_gram16.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box27654_1_gram16_run box27654_1_gram16_left_eq box27654_1_gram16_right_eq box27654_1_gram17_checked box27654_1_gram18_checked

private def box27654_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram15_right.bind (run row27654Orientation.signs 2 0x51745471))).map Grid.toRows)
private def box27654_1_gram27_run0 : Option (Grid 12) := box27654_1_gram27_run0Rows.map Grid.ofRows
private theorem box27654_1_gram27_run0_eq : (box27654_1_gram15_right.bind (run row27654Orientation.signs 2 0x51745471)) = box27654_1_gram27_run0 := by decide +kernel

private theorem box27654_1_gram27_run : box27654_1_gram15_right.bind (run row27654Orientation.signs 2 0x51745471) = box27654_1_gram27_run0 :=
  box27654_1_gram27_run0_eq

def box27654_1_gram27 : Tree 12 := .close 2 0x51745471
private theorem box27654_1_gram27_checked : box27654_1_gram27.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box27654_1_gram27_run (by decide +kernel)

def box27654_1_gram15 : Tree 12 := .split 0 0x0 1 7 (-58243955641274) box27654_1_gram16 box27654_1_gram27
private theorem box27654_1_gram15_checked : box27654_1_gram15.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box27654_1_gram15_run box27654_1_gram15_left_eq box27654_1_gram15_right_eq box27654_1_gram16_checked box27654_1_gram27_checked

def box27654_1_gram13 : Tree 12 := .split 2 0x95415471 0 7 (62142239410324) box27654_1_gram14 box27654_1_gram15
private theorem box27654_1_gram13_checked : box27654_1_gram13.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27654_1_gram13_run box27654_1_gram13_left_eq box27654_1_gram13_right_eq box27654_1_gram14_checked box27654_1_gram15_checked

def box27654_1_gram1 : Tree 12 := .split 1 0x8072 1 7 (-101807177052908) box27654_1_gram2 box27654_1_gram13
theorem box27654_1_gram1_checked : box27654_1_gram1.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27654_1_gram1_run box27654_1_gram1_left_eq box27654_1_gram1_right_eq box27654_1_gram2_checked box27654_1_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
