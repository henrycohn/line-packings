module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box09.Bounds

/-! # Gram checks for row 30129 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_9_gram58_run : box30129_9_gram2_right.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram2_right :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram2_right

private def box30129_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram2_right 0 0 5 8 (-84206047216767) false).map Grid.toRows)
private def box30129_9_gram58_left : Option (Grid 12) := box30129_9_gram58_leftRows.map Grid.ofRows
private theorem box30129_9_gram58_left_eq : splitChild? row30129Orientation.signs box30129_9_gram2_right 0 0 5 8 (-84206047216767) false = box30129_9_gram58_left := by decide +kernel

private def box30129_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram2_right 0 0 5 8 (-84206047216767) true).map Grid.toRows)
private def box30129_9_gram58_right : Option (Grid 12) := box30129_9_gram58_rightRows.map Grid.ofRows
private theorem box30129_9_gram58_right_eq : splitChild? row30129Orientation.signs box30129_9_gram2_right 0 0 5 8 (-84206047216767) true = box30129_9_gram58_right := by decide +kernel

private def box30129_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram58_left.bind (run row30129Orientation.signs 7 0x42b8b2a5a28585ba86b5ba85b485))).map Grid.toRows)
private def box30129_9_gram59_run0 : Option (Grid 12) := box30129_9_gram59_run0Rows.map Grid.ofRows
private theorem box30129_9_gram59_run0_eq : (box30129_9_gram58_left.bind (run row30129Orientation.signs 7 0x42b8b2a5a28585ba86b5ba85b485)) = box30129_9_gram59_run0 := by decide +kernel

private theorem box30129_9_gram59_run : box30129_9_gram58_left.bind (run row30129Orientation.signs 7 0x42b8b2a5a28585ba86b5ba85b485) = box30129_9_gram59_run0 :=
  box30129_9_gram59_run0_eq

private def box30129_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram59_run0 0 0 4 5 (72287998934570) false).map Grid.toRows)
private def box30129_9_gram59_left : Option (Grid 12) := box30129_9_gram59_leftRows.map Grid.ofRows
private theorem box30129_9_gram59_left_eq : splitChild? row30129Orientation.signs box30129_9_gram59_run0 0 0 4 5 (72287998934570) false = box30129_9_gram59_left := by decide +kernel

private def box30129_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram59_run0 0 0 4 5 (72287998934570) true).map Grid.toRows)
private def box30129_9_gram59_right : Option (Grid 12) := box30129_9_gram59_rightRows.map Grid.ofRows
private theorem box30129_9_gram59_right_eq : splitChild? row30129Orientation.signs box30129_9_gram59_run0 0 0 4 5 (72287998934570) true = box30129_9_gram59_right := by decide +kernel

private def box30129_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram59_left.bind (run row30129Orientation.signs 8 0x98549154549142b872a5b49542959154))).map Grid.toRows)
private def box30129_9_gram60_run0 : Option (Grid 12) := box30129_9_gram60_run0Rows.map Grid.ofRows
private theorem box30129_9_gram60_run0_eq : (box30129_9_gram59_left.bind (run row30129Orientation.signs 8 0x98549154549142b872a5b49542959154)) = box30129_9_gram60_run0 := by decide +kernel

private theorem box30129_9_gram60_run : box30129_9_gram59_left.bind (run row30129Orientation.signs 8 0x98549154549142b872a5b49542959154) = box30129_9_gram60_run0 :=
  box30129_9_gram60_run0_eq

private def box30129_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram60_run0 0 0 2 8 (-99162175445332) false).map Grid.toRows)
private def box30129_9_gram60_left : Option (Grid 12) := box30129_9_gram60_leftRows.map Grid.ofRows
private theorem box30129_9_gram60_left_eq : splitChild? row30129Orientation.signs box30129_9_gram60_run0 0 0 2 8 (-99162175445332) false = box30129_9_gram60_left := by decide +kernel

private def box30129_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram60_run0 0 0 2 8 (-99162175445332) true).map Grid.toRows)
private def box30129_9_gram60_right : Option (Grid 12) := box30129_9_gram60_rightRows.map Grid.ofRows
private theorem box30129_9_gram60_right_eq : splitChild? row30129Orientation.signs box30129_9_gram60_run0 0 0 2 8 (-99162175445332) true = box30129_9_gram60_right := by decide +kernel

private def box30129_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram60_left.bind (run row30129Orientation.signs 32 0x217071207210219492547254706360527642654250b1721042b864b5b265b194b28472547063b562b06260527642654250b1502142b8b49864b5b265b194b28472542154b562b062b052984265426032321042b8b49864b5b265b284925421546582b562984250213120321085ba64b842b8b498215486b298425491ba7131207195b194b284b754b254b49875942194925491549842549142b8))).map Grid.toRows)
private def box30129_9_gram61_run0 : Option (Grid 12) := box30129_9_gram61_run0Rows.map Grid.ofRows
private theorem box30129_9_gram61_run0_eq : (box30129_9_gram60_left.bind (run row30129Orientation.signs 32 0x217071207210219492547254706360527642654250b1721042b864b5b265b194b28472547063b562b06260527642654250b1502142b8b49864b5b265b194b28472542154b562b062b052984265426032321042b8b49864b5b265b284925421546582b562984250213120321085ba64b842b8b498215486b298425491ba7131207195b194b284b754b254b49875942194925491549842549142b8)) = box30129_9_gram61_run0 := by decide +kernel

private def box30129_9_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram61_run0.bind (run row30129Orientation.signs 32 0x217071207210219492547254706360527642654250b1721042b864b5b265b194b28472547063b562b06260527642654250b1502142b8b49864b5b265b194b28472542154b562b062b052984265426032321042b8b49864b5b265))).map Grid.toRows)
private def box30129_9_gram61_run32 : Option (Grid 12) := box30129_9_gram61_run32Rows.map Grid.ofRows
private theorem box30129_9_gram61_run32_eq : (box30129_9_gram61_run0.bind (run row30129Orientation.signs 32 0x217071207210219492547254706360527642654250b1721042b864b5b265b194b28472547063b562b06260527642654250b1502142b8b49864b5b265b194b28472542154b562b062b052984265426032321042b8b49864b5b265)) = box30129_9_gram61_run32 := by decide +kernel

private def box30129_9_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram61_run32.bind (run row30129Orientation.signs 13 0x217071207210219492547254706360527642654250b1721042b8))).map Grid.toRows)
private def box30129_9_gram61_run64 : Option (Grid 12) := box30129_9_gram61_run64Rows.map Grid.ofRows
private theorem box30129_9_gram61_run64_eq : (box30129_9_gram61_run32.bind (run row30129Orientation.signs 13 0x217071207210219492547254706360527642654250b1721042b8)) = box30129_9_gram61_run64 := by decide +kernel

private theorem box30129_9_gram61_run : box30129_9_gram60_left.bind (run row30129Orientation.signs 77 0x217071207210219492547254706360527642654250b1721042b864b5b265b194b28472547063b562b06260527642654250b1502142b8b49864b5b265b194b28472542154b562b062b052984265426032321042b8b49864b5b265b284925421546582b562984250213120321085ba64b842b8b498215486b298425491ba7131207195b194b284b754b254b49875942194925491549842549142b8) = box30129_9_gram61_run64 :=
  run_from_eq row30129Orientation.signs 32 45 0x217071207210219492547254706360527642654250b1721042b864b5b265b194b28472547063b562b06260527642654250b1502142b8b49864b5b265b194b28472542154b562b062b052984265426032321042b8b49864b5b265b284925421546582b562984250213120321085ba64b842b8b498215486b298425491ba7131207195b194b284b754b254b49875942194925491549842549142b8 box30129_9_gram61_run0_eq (run_from_eq row30129Orientation.signs 32 13 0x217071207210219492547254706360527642654250b1721042b864b5b265b194b28472547063b562b06260527642654250b1502142b8b49864b5b265b194b28472542154b562b062b052984265426032321042b8b49864b5b265 box30129_9_gram61_run32_eq (box30129_9_gram61_run64_eq))

def box30129_9_gram61 : Tree 12 := .close 77 0x217071207210219492547254706360527642654250b1721042b864b5b265b194b28472547063b562b06260527642654250b1502142b8b49864b5b265b194b28472542154b562b062b052984265426032321042b8b49864b5b265b284925421546582b562984250213120321085ba64b842b8b498215486b298425491ba7131207195b194b284b754b254b49875942194925491549842549142b8
private theorem box30129_9_gram61_checked : box30129_9_gram61.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram60_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram61_run (by decide +kernel)

private def box30129_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram60_right.bind (run row30129Orientation.signs 10 0xa482a45242b8a2b582b5b2a5a285b284b2545491))).map Grid.toRows)
private def box30129_9_gram62_run0 : Option (Grid 12) := box30129_9_gram62_run0Rows.map Grid.ofRows
private theorem box30129_9_gram62_run0_eq : (box30129_9_gram60_right.bind (run row30129Orientation.signs 10 0xa482a45242b8a2b582b5b2a5a285b284b2545491)) = box30129_9_gram62_run0 := by decide +kernel

private theorem box30129_9_gram62_run : box30129_9_gram60_right.bind (run row30129Orientation.signs 10 0xa482a45242b8a2b582b5b2a5a285b284b2545491) = box30129_9_gram62_run0 :=
  box30129_9_gram62_run0_eq

def box30129_9_gram62 : Tree 12 := .close 10 0xa482a45242b8a2b582b5b2a5a285b284b2545491
private theorem box30129_9_gram62_checked : box30129_9_gram62.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram60_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram62_run (by decide +kernel)

def box30129_9_gram60 : Tree 12 := .split 8 0x98549154549142b872a5b49542959154 2 8 (-99162175445332) box30129_9_gram61 box30129_9_gram62
private theorem box30129_9_gram60_checked : box30129_9_gram60.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram59_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram60_run box30129_9_gram60_left_eq box30129_9_gram60_right_eq box30129_9_gram61_checked box30129_9_gram62_checked

private def box30129_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram59_right.bind (run row30129Orientation.signs 7 0x42512194425142b8b48521949154))).map Grid.toRows)
private def box30129_9_gram63_run0 : Option (Grid 12) := box30129_9_gram63_run0Rows.map Grid.ofRows
private theorem box30129_9_gram63_run0_eq : (box30129_9_gram59_right.bind (run row30129Orientation.signs 7 0x42512194425142b8b48521949154)) = box30129_9_gram63_run0 := by decide +kernel

private theorem box30129_9_gram63_run : box30129_9_gram59_right.bind (run row30129Orientation.signs 7 0x42512194425142b8b48521949154) = box30129_9_gram63_run0 :=
  box30129_9_gram63_run0_eq

private def box30129_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram63_run0 0 0 2 8 (-99162175445332) false).map Grid.toRows)
private def box30129_9_gram63_left : Option (Grid 12) := box30129_9_gram63_leftRows.map Grid.ofRows
private theorem box30129_9_gram63_left_eq : splitChild? row30129Orientation.signs box30129_9_gram63_run0 0 0 2 8 (-99162175445332) false = box30129_9_gram63_left := by decide +kernel

private def box30129_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram63_run0 0 0 2 8 (-99162175445332) true).map Grid.toRows)
private def box30129_9_gram63_right : Option (Grid 12) := box30129_9_gram63_rightRows.map Grid.ofRows
private theorem box30129_9_gram63_right_eq : splitChild? row30129Orientation.signs box30129_9_gram63_run0 0 0 2 8 (-99162175445332) true = box30129_9_gram63_right := by decide +kernel

private def box30129_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram63_left.bind (run row30129Orientation.signs 6 0x42513120219442b865829852))).map Grid.toRows)
private def box30129_9_gram64_run0 : Option (Grid 12) := box30129_9_gram64_run0Rows.map Grid.ofRows
private theorem box30129_9_gram64_run0_eq : (box30129_9_gram63_left.bind (run row30129Orientation.signs 6 0x42513120219442b865829852)) = box30129_9_gram64_run0 := by decide +kernel

private theorem box30129_9_gram64_run : box30129_9_gram63_left.bind (run row30129Orientation.signs 6 0x42513120219442b865829852) = box30129_9_gram64_run0 :=
  box30129_9_gram64_run0_eq

private def box30129_9_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram64_run0 0 0 5 8 (-111497408321091) false).map Grid.toRows)
private def box30129_9_gram64_left : Option (Grid 12) := box30129_9_gram64_leftRows.map Grid.ofRows
private theorem box30129_9_gram64_left_eq : splitChild? row30129Orientation.signs box30129_9_gram64_run0 0 0 5 8 (-111497408321091) false = box30129_9_gram64_left := by decide +kernel

private def box30129_9_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram64_run0 0 0 5 8 (-111497408321091) true).map Grid.toRows)
private def box30129_9_gram64_right : Option (Grid 12) := box30129_9_gram64_rightRows.map Grid.ofRows
private theorem box30129_9_gram64_right_eq : splitChild? row30129Orientation.signs box30129_9_gram64_run0 0 0 5 8 (-111497408321091) true = box30129_9_gram64_right := by decide +kernel

private def box30129_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram64_left.bind (run row30129Orientation.signs 32 0x50bab097a0975097a0b5709550747564b75490737063406290524052764265b150b1546164517230612042b893a764b561b560b5b265b0547063b0624062a9526052405276426542504250b1b2a1a361645142516120312064b5a2b5a1b561b560b5b2a572a5ba85a28521947654b0624062b0526052a642654250b1b2a16451321085ba54b842b864b5a2b5a1b521b5b2a5ba85a2857285b062a452615265426032b2a1645150213120321085ba61ba42b864b5a1b521b5b2a5ba85a28565b261a26152a0526542b2513120321085ba42b8a9b5a6b5a2b5a1b5b2a5ba85a285b294b1942194654285ba64b842b8b5a8759886b5b2a5ba85b485a285b185))).map Grid.toRows)
private def box30129_9_gram65_run0 : Option (Grid 12) := box30129_9_gram65_run0Rows.map Grid.ofRows
private theorem box30129_9_gram65_run0_eq : (box30129_9_gram64_left.bind (run row30129Orientation.signs 32 0x50bab097a0975097a0b5709550747564b75490737063406290524052764265b150b1546164517230612042b893a764b561b560b5b265b0547063b0624062a9526052405276426542504250b1b2a1a361645142516120312064b5a2b5a1b561b560b5b2a572a5ba85a28521947654b0624062b0526052a642654250b1b2a16451321085ba54b842b864b5a2b5a1b521b5b2a5ba85a2857285b062a452615265426032b2a1645150213120321085ba61ba42b864b5a1b521b5b2a5ba85a28565b261a26152a0526542b2513120321085ba42b8a9b5a6b5a2b5a1b5b2a5ba85a285b294b1942194654285ba64b842b8b5a8759886b5b2a5ba85b485a285b185)) = box30129_9_gram65_run0 := by decide +kernel

private def box30129_9_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram65_run0.bind (run row30129Orientation.signs 32 0x50bab097a0975097a0b5709550747564b75490737063406290524052764265b150b1546164517230612042b893a764b561b560b5b265b0547063b0624062a9526052405276426542504250b1b2a1a361645142516120312064b5a2b5a1b561b560b5b2a572a5ba85a28521947654b0624062b0526052a642654250b1b2a16451321085ba54b842b864b5a2b5a1b521b5b2a5ba85a2857285b062a452615265426032b2a1645150213120321085ba61ba42b864b5a1b521b5b2a5ba85a285))).map Grid.toRows)
private def box30129_9_gram65_run32 : Option (Grid 12) := box30129_9_gram65_run32Rows.map Grid.ofRows
private theorem box30129_9_gram65_run32_eq : (box30129_9_gram65_run0.bind (run row30129Orientation.signs 32 0x50bab097a0975097a0b5709550747564b75490737063406290524052764265b150b1546164517230612042b893a764b561b560b5b265b0547063b0624062a9526052405276426542504250b1b2a1a361645142516120312064b5a2b5a1b561b560b5b2a572a5ba85a28521947654b0624062b0526052a642654250b1b2a16451321085ba54b842b864b5a2b5a1b521b5b2a5ba85a2857285b062a452615265426032b2a1645150213120321085ba61ba42b864b5a1b521b5b2a5ba85a285)) = box30129_9_gram65_run32 := by decide +kernel

private def box30129_9_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram65_run32.bind (run row30129Orientation.signs 32 0x50bab097a0975097a0b5709550747564b75490737063406290524052764265b150b1546164517230612042b893a764b561b560b5b265b0547063b0624062a9526052405276426542504250b1b2a1a361645142516120312064b5a2b5a1b561b560b5b2a572a5ba85a28521947654b0624062b0526052a642654250b1b2a1))).map Grid.toRows)
private def box30129_9_gram65_run64 : Option (Grid 12) := box30129_9_gram65_run64Rows.map Grid.ofRows
private theorem box30129_9_gram65_run64_eq : (box30129_9_gram65_run32.bind (run row30129Orientation.signs 32 0x50bab097a0975097a0b5709550747564b75490737063406290524052764265b150b1546164517230612042b893a764b561b560b5b265b0547063b0624062a9526052405276426542504250b1b2a1a361645142516120312064b5a2b5a1b561b560b5b2a572a5ba85a28521947654b0624062b0526052a642654250b1b2a1)) = box30129_9_gram65_run64 := by decide +kernel

private def box30129_9_gram65_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram65_run64.bind (run row30129Orientation.signs 31 0x50bab097a0975097a0b5709550747564b75490737063406290524052764265b150b1546164517230612042b893a764b561b560b5b265b0547063b0624062))).map Grid.toRows)
private def box30129_9_gram65_run96 : Option (Grid 12) := box30129_9_gram65_run96Rows.map Grid.ofRows
private theorem box30129_9_gram65_run96_eq : (box30129_9_gram65_run64.bind (run row30129Orientation.signs 31 0x50bab097a0975097a0b5709550747564b75490737063406290524052764265b150b1546164517230612042b893a764b561b560b5b265b0547063b0624062)) = box30129_9_gram65_run96 := by decide +kernel

private theorem box30129_9_gram65_run : box30129_9_gram64_left.bind (run row30129Orientation.signs 127 0x50bab097a0975097a0b5709550747564b75490737063406290524052764265b150b1546164517230612042b893a764b561b560b5b265b0547063b0624062a9526052405276426542504250b1b2a1a361645142516120312064b5a2b5a1b561b560b5b2a572a5ba85a28521947654b0624062b0526052a642654250b1b2a16451321085ba54b842b864b5a2b5a1b521b5b2a5ba85a2857285b062a452615265426032b2a1645150213120321085ba61ba42b864b5a1b521b5b2a5ba85a28565b261a26152a0526542b2513120321085ba42b8a9b5a6b5a2b5a1b5b2a5ba85a285b294b1942194654285ba64b842b8b5a8759886b5b2a5ba85b485a285b185) = box30129_9_gram65_run96 :=
  run_from_eq row30129Orientation.signs 32 95 0x50bab097a0975097a0b5709550747564b75490737063406290524052764265b150b1546164517230612042b893a764b561b560b5b265b0547063b0624062a9526052405276426542504250b1b2a1a361645142516120312064b5a2b5a1b561b560b5b2a572a5ba85a28521947654b0624062b0526052a642654250b1b2a16451321085ba54b842b864b5a2b5a1b521b5b2a5ba85a2857285b062a452615265426032b2a1645150213120321085ba61ba42b864b5a1b521b5b2a5ba85a28565b261a26152a0526542b2513120321085ba42b8a9b5a6b5a2b5a1b5b2a5ba85a285b294b1942194654285ba64b842b8b5a8759886b5b2a5ba85b485a285b185 box30129_9_gram65_run0_eq (run_from_eq row30129Orientation.signs 32 63 0x50bab097a0975097a0b5709550747564b75490737063406290524052764265b150b1546164517230612042b893a764b561b560b5b265b0547063b0624062a9526052405276426542504250b1b2a1a361645142516120312064b5a2b5a1b561b560b5b2a572a5ba85a28521947654b0624062b0526052a642654250b1b2a16451321085ba54b842b864b5a2b5a1b521b5b2a5ba85a2857285b062a452615265426032b2a1645150213120321085ba61ba42b864b5a1b521b5b2a5ba85a285 box30129_9_gram65_run32_eq (run_from_eq row30129Orientation.signs 32 31 0x50bab097a0975097a0b5709550747564b75490737063406290524052764265b150b1546164517230612042b893a764b561b560b5b265b0547063b0624062a9526052405276426542504250b1b2a1a361645142516120312064b5a2b5a1b561b560b5b2a572a5ba85a28521947654b0624062b0526052a642654250b1b2a1 box30129_9_gram65_run64_eq (box30129_9_gram65_run96_eq)))

def box30129_9_gram65 : Tree 12 := .close 127 0x50bab097a0975097a0b5709550747564b75490737063406290524052764265b150b1546164517230612042b893a764b561b560b5b265b0547063b0624062a9526052405276426542504250b1b2a1a361645142516120312064b5a2b5a1b561b560b5b2a572a5ba85a28521947654b0624062b0526052a642654250b1b2a16451321085ba54b842b864b5a2b5a1b521b5b2a5ba85a2857285b062a452615265426032b2a1645150213120321085ba61ba42b864b5a1b521b5b2a5ba85a28565b261a26152a0526542b2513120321085ba42b8a9b5a6b5a2b5a1b5b2a5ba85a285b294b1942194654285ba64b842b8b5a8759886b5b2a5ba85b485a285b185
private theorem box30129_9_gram65_checked : box30129_9_gram65.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram64_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram65_run (by decide +kernel)

private def box30129_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram64_right.bind (run row30129Orientation.signs 7 0x3120219442b8b2a572a5a285b185))).map Grid.toRows)
private def box30129_9_gram66_run0 : Option (Grid 12) := box30129_9_gram66_run0Rows.map Grid.ofRows
private theorem box30129_9_gram66_run0_eq : (box30129_9_gram64_right.bind (run row30129Orientation.signs 7 0x3120219442b8b2a572a5a285b185)) = box30129_9_gram66_run0 := by decide +kernel

private theorem box30129_9_gram66_run : box30129_9_gram64_right.bind (run row30129Orientation.signs 7 0x3120219442b8b2a572a5a285b185) = box30129_9_gram66_run0 :=
  box30129_9_gram66_run0_eq

private def box30129_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram66_run0 0 0 4 5 (94644550425807) false).map Grid.toRows)
private def box30129_9_gram66_left : Option (Grid 12) := box30129_9_gram66_leftRows.map Grid.ofRows
private theorem box30129_9_gram66_left_eq : splitChild? row30129Orientation.signs box30129_9_gram66_run0 0 0 4 5 (94644550425807) false = box30129_9_gram66_left := by decide +kernel

private def box30129_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram66_run0 0 0 4 5 (94644550425807) true).map Grid.toRows)
private def box30129_9_gram66_right : Option (Grid 12) := box30129_9_gram66_rightRows.map Grid.ofRows
private theorem box30129_9_gram66_right_eq : splitChild? row30129Orientation.signs box30129_9_gram66_run0 0 0 4 5 (94644550425807) true = box30129_9_gram66_right := by decide +kernel

private def box30129_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram66_left.bind (run row30129Orientation.signs 32 0x5064607340527642654250426451704150416450723071206120721061baa6b564b560b5ba85b05470636582b482b562b0624062605240527642504250b1645072306120321042b864b560b5b265b194b2847254706386b2b1a26582b482b562b0624062b052605240527642504250b1723042b864b5a2b5b265b194b284706386b2b1a26582b482b0624062b052605250b13120321042b864b5a2b5ba85b265765486b26582b562b062b0526032502131203210b194b2847254215486b2b48242b864b5b265658264b886b2b284b29431203210b498719575949154215498424251))).map Grid.toRows)
private def box30129_9_gram67_run0 : Option (Grid 12) := box30129_9_gram67_run0Rows.map Grid.ofRows
private theorem box30129_9_gram67_run0_eq : (box30129_9_gram66_left.bind (run row30129Orientation.signs 32 0x5064607340527642654250426451704150416450723071206120721061baa6b564b560b5ba85b05470636582b482b562b0624062605240527642504250b1645072306120321042b864b560b5b265b194b2847254706386b2b1a26582b482b562b0624062b052605240527642504250b1723042b864b5a2b5b265b194b284706386b2b1a26582b482b0624062b052605250b13120321042b864b5a2b5ba85b265765486b26582b562b062b0526032502131203210b194b2847254215486b2b48242b864b5b265658264b886b2b284b29431203210b498719575949154215498424251)) = box30129_9_gram67_run0 := by decide +kernel

private def box30129_9_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram67_run0.bind (run row30129Orientation.signs 32 0x5064607340527642654250426451704150416450723071206120721061baa6b564b560b5ba85b05470636582b482b562b0624062605240527642504250b1645072306120321042b864b560b5b265b194b2847254706386b2b1a26582b482b562b0624062b052605240527642504250b1723042b864b5a2b5b265b194b284706386b2b1a26582b482b0624062b052605250b13120321042b864b5a2b5ba85b2657654))).map Grid.toRows)
private def box30129_9_gram67_run32 : Option (Grid 12) := box30129_9_gram67_run32Rows.map Grid.ofRows
private theorem box30129_9_gram67_run32_eq : (box30129_9_gram67_run0.bind (run row30129Orientation.signs 32 0x5064607340527642654250426451704150416450723071206120721061baa6b564b560b5ba85b05470636582b482b562b0624062605240527642504250b1645072306120321042b864b560b5b265b194b2847254706386b2b1a26582b482b562b0624062b052605240527642504250b1723042b864b5a2b5b265b194b284706386b2b1a26582b482b0624062b052605250b13120321042b864b5a2b5ba85b2657654)) = box30129_9_gram67_run32 := by decide +kernel

private def box30129_9_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram67_run32.bind (run row30129Orientation.signs 32 0x5064607340527642654250426451704150416450723071206120721061baa6b564b560b5ba85b05470636582b482b562b0624062605240527642504250b1645072306120321042b864b560b5b265b194b2847254706386b2b1a26582b482b562b062))).map Grid.toRows)
private def box30129_9_gram67_run64 : Option (Grid 12) := box30129_9_gram67_run64Rows.map Grid.ofRows
private theorem box30129_9_gram67_run64_eq : (box30129_9_gram67_run32.bind (run row30129Orientation.signs 32 0x5064607340527642654250426451704150416450723071206120721061baa6b564b560b5ba85b05470636582b482b562b0624062605240527642504250b1645072306120321042b864b560b5b265b194b2847254706386b2b1a26582b482b562b062)) = box30129_9_gram67_run64 := by decide +kernel

private def box30129_9_gram67_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram67_run64.bind (run row30129Orientation.signs 17 0x5064607340527642654250426451704150416450723071206120721061baa6b564b5))).map Grid.toRows)
private def box30129_9_gram67_run96 : Option (Grid 12) := box30129_9_gram67_run96Rows.map Grid.ofRows
private theorem box30129_9_gram67_run96_eq : (box30129_9_gram67_run64.bind (run row30129Orientation.signs 17 0x5064607340527642654250426451704150416450723071206120721061baa6b564b5)) = box30129_9_gram67_run96 := by decide +kernel

private theorem box30129_9_gram67_run : box30129_9_gram66_left.bind (run row30129Orientation.signs 113 0x5064607340527642654250426451704150416450723071206120721061baa6b564b560b5ba85b05470636582b482b562b0624062605240527642504250b1645072306120321042b864b560b5b265b194b2847254706386b2b1a26582b482b562b0624062b052605240527642504250b1723042b864b5a2b5b265b194b284706386b2b1a26582b482b0624062b052605250b13120321042b864b5a2b5ba85b265765486b26582b562b062b0526032502131203210b194b2847254215486b2b48242b864b5b265658264b886b2b284b29431203210b498719575949154215498424251) = box30129_9_gram67_run96 :=
  run_from_eq row30129Orientation.signs 32 81 0x5064607340527642654250426451704150416450723071206120721061baa6b564b560b5ba85b05470636582b482b562b0624062605240527642504250b1645072306120321042b864b560b5b265b194b2847254706386b2b1a26582b482b562b0624062b052605240527642504250b1723042b864b5a2b5b265b194b284706386b2b1a26582b482b0624062b052605250b13120321042b864b5a2b5ba85b265765486b26582b562b062b0526032502131203210b194b2847254215486b2b48242b864b5b265658264b886b2b284b29431203210b498719575949154215498424251 box30129_9_gram67_run0_eq (run_from_eq row30129Orientation.signs 32 49 0x5064607340527642654250426451704150416450723071206120721061baa6b564b560b5ba85b05470636582b482b562b0624062605240527642504250b1645072306120321042b864b560b5b265b194b2847254706386b2b1a26582b482b562b0624062b052605240527642504250b1723042b864b5a2b5b265b194b284706386b2b1a26582b482b0624062b052605250b13120321042b864b5a2b5ba85b2657654 box30129_9_gram67_run32_eq (run_from_eq row30129Orientation.signs 32 17 0x5064607340527642654250426451704150416450723071206120721061baa6b564b560b5ba85b05470636582b482b562b0624062605240527642504250b1645072306120321042b864b560b5b265b194b2847254706386b2b1a26582b482b562b062 box30129_9_gram67_run64_eq (box30129_9_gram67_run96_eq)))

def box30129_9_gram67 : Tree 12 := .close 113 0x5064607340527642654250426451704150416450723071206120721061baa6b564b560b5ba85b05470636582b482b562b0624062605240527642504250b1645072306120321042b864b560b5b265b194b2847254706386b2b1a26582b482b562b0624062b052605240527642504250b1723042b864b5a2b5b265b194b284706386b2b1a26582b482b0624062b052605250b13120321042b864b5a2b5ba85b265765486b26582b562b062b0526032502131203210b194b2847254215486b2b48242b864b5b265658264b886b2b284b29431203210b498719575949154215498424251
private theorem box30129_9_gram67_checked : box30129_9_gram67.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram66_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram67_run (by decide +kernel)

private def box30129_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram66_right.bind (run row30129Orientation.signs 32 0x105250b1b56165416450b120612061ba60b5b1942194b054b482b0624062605240526142504250b142b8a6b564b5ba85b2656582b562b062b052603250b1321064b82194b28486b2b562b062b05260323120321042b8b194b284502131203210b485b294219491544251))).map Grid.toRows)
private def box30129_9_gram68_run0 : Option (Grid 12) := box30129_9_gram68_run0Rows.map Grid.ofRows
private theorem box30129_9_gram68_run0_eq : (box30129_9_gram66_right.bind (run row30129Orientation.signs 32 0x105250b1b56165416450b120612061ba60b5b1942194b054b482b0624062605240526142504250b142b8a6b564b5ba85b2656582b562b062b052603250b1321064b82194b28486b2b562b062b05260323120321042b8b194b284502131203210b485b294219491544251)) = box30129_9_gram68_run0 := by decide +kernel

private def box30129_9_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram68_run0.bind (run row30129Orientation.signs 21 0x105250b1b56165416450b120612061ba60b5b1942194b054b482b0624062605240526142504250b142b8))).map Grid.toRows)
private def box30129_9_gram68_run32 : Option (Grid 12) := box30129_9_gram68_run32Rows.map Grid.ofRows
private theorem box30129_9_gram68_run32_eq : (box30129_9_gram68_run0.bind (run row30129Orientation.signs 21 0x105250b1b56165416450b120612061ba60b5b1942194b054b482b0624062605240526142504250b142b8)) = box30129_9_gram68_run32 := by decide +kernel

private theorem box30129_9_gram68_run : box30129_9_gram66_right.bind (run row30129Orientation.signs 53 0x105250b1b56165416450b120612061ba60b5b1942194b054b482b0624062605240526142504250b142b8a6b564b5ba85b2656582b562b062b052603250b1321064b82194b28486b2b562b062b05260323120321042b8b194b284502131203210b485b294219491544251) = box30129_9_gram68_run32 :=
  run_from_eq row30129Orientation.signs 32 21 0x105250b1b56165416450b120612061ba60b5b1942194b054b482b0624062605240526142504250b142b8a6b564b5ba85b2656582b562b062b052603250b1321064b82194b28486b2b562b062b05260323120321042b8b194b284502131203210b485b294219491544251 box30129_9_gram68_run0_eq (box30129_9_gram68_run32_eq)

def box30129_9_gram68 : Tree 12 := .close 53 0x105250b1b56165416450b120612061ba60b5b1942194b054b482b0624062605240526142504250b142b8a6b564b5ba85b2656582b562b062b052603250b1321064b82194b28486b2b562b062b05260323120321042b8b194b284502131203210b485b294219491544251
private theorem box30129_9_gram68_checked : box30129_9_gram68.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram66_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram68_run (by decide +kernel)

def box30129_9_gram66 : Tree 12 := .split 7 0x3120219442b8b2a572a5a285b185 4 5 (94644550425807) box30129_9_gram67 box30129_9_gram68
private theorem box30129_9_gram66_checked : box30129_9_gram66.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram64_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram66_run box30129_9_gram66_left_eq box30129_9_gram66_right_eq box30129_9_gram67_checked box30129_9_gram68_checked

def box30129_9_gram64 : Tree 12 := .split 6 0x42513120219442b865829852 5 8 (-111497408321091) box30129_9_gram65 box30129_9_gram66
private theorem box30129_9_gram64_checked : box30129_9_gram64.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram63_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram64_run box30129_9_gram64_left_eq box30129_9_gram64_right_eq box30129_9_gram65_checked box30129_9_gram66_checked

private def box30129_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram63_right.bind (run row30129Orientation.signs 13 0x82b5b28442b882b5b284425142b882b52194b28442b8b2a5a285))).map Grid.toRows)
private def box30129_9_gram69_run0 : Option (Grid 12) := box30129_9_gram69_run0Rows.map Grid.ofRows
private theorem box30129_9_gram69_run0_eq : (box30129_9_gram63_right.bind (run row30129Orientation.signs 13 0x82b5b28442b882b5b284425142b882b52194b28442b8b2a5a285)) = box30129_9_gram69_run0 := by decide +kernel

private theorem box30129_9_gram69_run : box30129_9_gram63_right.bind (run row30129Orientation.signs 13 0x82b5b28442b882b5b284425142b882b52194b28442b8b2a5a285) = box30129_9_gram69_run0 :=
  box30129_9_gram69_run0_eq

def box30129_9_gram69 : Tree 12 := .close 13 0x82b5b28442b882b5b284425142b882b52194b28442b8b2a5a285
private theorem box30129_9_gram69_checked : box30129_9_gram69.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram63_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram69_run (by decide +kernel)

def box30129_9_gram63 : Tree 12 := .split 7 0x42512194425142b8b48521949154 2 8 (-99162175445332) box30129_9_gram64 box30129_9_gram69
private theorem box30129_9_gram63_checked : box30129_9_gram63.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram59_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram63_run box30129_9_gram63_left_eq box30129_9_gram63_right_eq box30129_9_gram64_checked box30129_9_gram69_checked

def box30129_9_gram59 : Tree 12 := .split 7 0x42b8b2a5a28585ba86b5ba85b485 4 5 (72287998934570) box30129_9_gram60 box30129_9_gram63
private theorem box30129_9_gram59_checked : box30129_9_gram59.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram58_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram59_run box30129_9_gram59_left_eq box30129_9_gram59_right_eq box30129_9_gram60_checked box30129_9_gram63_checked

private theorem box30129_9_gram70_run : box30129_9_gram58_right.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram58_right :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram58_right

private def box30129_9_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram58_right 0 0 4 5 (72287998934570) false).map Grid.toRows)
private def box30129_9_gram70_left : Option (Grid 12) := box30129_9_gram70_leftRows.map Grid.ofRows
private theorem box30129_9_gram70_left_eq : splitChild? row30129Orientation.signs box30129_9_gram58_right 0 0 4 5 (72287998934570) false = box30129_9_gram70_left := by decide +kernel

private def box30129_9_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram58_right 0 0 4 5 (72287998934570) true).map Grid.toRows)
private def box30129_9_gram70_right : Option (Grid 12) := box30129_9_gram70_rightRows.map Grid.ofRows
private theorem box30129_9_gram70_right_eq : splitChild? row30129Orientation.signs box30129_9_gram58_right 0 0 4 5 (72287998934570) true = box30129_9_gram70_right := by decide +kernel

private def box30129_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram70_left.bind (run row30129Orientation.signs 13 0xb874b754875474b9b487b784b75487545491b495b48575949154))).map Grid.toRows)
private def box30129_9_gram71_run0 : Option (Grid 12) := box30129_9_gram71_run0Rows.map Grid.ofRows
private theorem box30129_9_gram71_run0_eq : (box30129_9_gram70_left.bind (run row30129Orientation.signs 13 0xb874b754875474b9b487b784b75487545491b495b48575949154)) = box30129_9_gram71_run0 := by decide +kernel

private theorem box30129_9_gram71_run : box30129_9_gram70_left.bind (run row30129Orientation.signs 13 0xb874b754875474b9b487b784b75487545491b495b48575949154) = box30129_9_gram71_run0 :=
  box30129_9_gram71_run0_eq

def box30129_9_gram71 : Tree 12 := .close 13 0xb874b754875474b9b487b784b75487545491b495b48575949154
private theorem box30129_9_gram71_checked : box30129_9_gram71.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram70_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram71_run (by decide +kernel)

private def box30129_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram70_right.bind (run row30129Orientation.signs 4 0xb48581a475949154))).map Grid.toRows)
private def box30129_9_gram72_run0 : Option (Grid 12) := box30129_9_gram72_run0Rows.map Grid.ofRows
private theorem box30129_9_gram72_run0_eq : (box30129_9_gram70_right.bind (run row30129Orientation.signs 4 0xb48581a475949154)) = box30129_9_gram72_run0 := by decide +kernel

private theorem box30129_9_gram72_run : box30129_9_gram70_right.bind (run row30129Orientation.signs 4 0xb48581a475949154) = box30129_9_gram72_run0 :=
  box30129_9_gram72_run0_eq

private def box30129_9_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram72_run0 0 0 2 8 (-99162175445332) false).map Grid.toRows)
private def box30129_9_gram72_left : Option (Grid 12) := box30129_9_gram72_leftRows.map Grid.ofRows
private theorem box30129_9_gram72_left_eq : splitChild? row30129Orientation.signs box30129_9_gram72_run0 0 0 2 8 (-99162175445332) false = box30129_9_gram72_left := by decide +kernel

private def box30129_9_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram72_run0 0 0 2 8 (-99162175445332) true).map Grid.toRows)
private def box30129_9_gram72_right : Option (Grid 12) := box30129_9_gram72_rightRows.map Grid.ofRows
private theorem box30129_9_gram72_right_eq : splitChild? row30129Orientation.signs box30129_9_gram72_run0 0 0 2 8 (-99162175445332) true = box30129_9_gram72_right := by decide +kernel

private def box30129_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram72_left.bind (run row30129Orientation.signs 7 0x42b886b5658286b5b26565828652))).map Grid.toRows)
private def box30129_9_gram73_run0 : Option (Grid 12) := box30129_9_gram73_run0Rows.map Grid.ofRows
private theorem box30129_9_gram73_run0_eq : (box30129_9_gram72_left.bind (run row30129Orientation.signs 7 0x42b886b5658286b5b26565828652)) = box30129_9_gram73_run0 := by decide +kernel

private theorem box30129_9_gram73_run : box30129_9_gram72_left.bind (run row30129Orientation.signs 7 0x42b886b5658286b5b26565828652) = box30129_9_gram73_run0 :=
  box30129_9_gram73_run0_eq

private def box30129_9_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram73_run0 0 0 5 8 (-53761727039341) false).map Grid.toRows)
private def box30129_9_gram73_left : Option (Grid 12) := box30129_9_gram73_leftRows.map Grid.ofRows
private theorem box30129_9_gram73_left_eq : splitChild? row30129Orientation.signs box30129_9_gram73_run0 0 0 5 8 (-53761727039341) false = box30129_9_gram73_left := by decide +kernel

private def box30129_9_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram73_run0 0 0 5 8 (-53761727039341) true).map Grid.toRows)
private def box30129_9_gram73_right : Option (Grid 12) := box30129_9_gram73_rightRows.map Grid.ofRows
private theorem box30129_9_gram73_right_eq : splitChild? row30129Orientation.signs box30129_9_gram73_run0 0 0 5 8 (-53761727039341) true = box30129_9_gram73_right := by decide +kernel

private def box30129_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram73_left.bind (run row30129Orientation.signs 16 0x64b82194b265658242b886b5b265658286b5658286b572a5b485b285a2856582))).map Grid.toRows)
private def box30129_9_gram74_run0 : Option (Grid 12) := box30129_9_gram74_run0Rows.map Grid.ofRows
private theorem box30129_9_gram74_run0_eq : (box30129_9_gram73_left.bind (run row30129Orientation.signs 16 0x64b82194b265658242b886b5b265658286b5658286b572a5b485b285a2856582)) = box30129_9_gram74_run0 := by decide +kernel

private theorem box30129_9_gram74_run : box30129_9_gram73_left.bind (run row30129Orientation.signs 16 0x64b82194b265658242b886b5b265658286b5658286b572a5b485b285a2856582) = box30129_9_gram74_run0 :=
  box30129_9_gram74_run0_eq

private def box30129_9_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram74_run0 0 0 4 5 (94644550425807) false).map Grid.toRows)
private def box30129_9_gram74_left : Option (Grid 12) := box30129_9_gram74_leftRows.map Grid.ofRows
private theorem box30129_9_gram74_left_eq : splitChild? row30129Orientation.signs box30129_9_gram74_run0 0 0 4 5 (94644550425807) false = box30129_9_gram74_left := by decide +kernel

private def box30129_9_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram74_run0 0 0 4 5 (94644550425807) true).map Grid.toRows)
private def box30129_9_gram74_right : Option (Grid 12) := box30129_9_gram74_rightRows.map Grid.ofRows
private theorem box30129_9_gram74_right_eq : splitChild? row30129Orientation.signs box30129_9_gram74_run0 0 0 4 5 (94644550425807) true = box30129_9_gram74_right := by decide +kernel

private def box30129_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram74_left.bind (run row30129Orientation.signs 13 0x42b8b498b485b285b26582546582984285424285985482544251))).map Grid.toRows)
private def box30129_9_gram75_run0 : Option (Grid 12) := box30129_9_gram75_run0Rows.map Grid.ofRows
private theorem box30129_9_gram75_run0_eq : (box30129_9_gram74_left.bind (run row30129Orientation.signs 13 0x42b8b498b485b285b26582546582984285424285985482544251)) = box30129_9_gram75_run0 := by decide +kernel

private theorem box30129_9_gram75_run : box30129_9_gram74_left.bind (run row30129Orientation.signs 13 0x42b8b498b485b285b26582546582984285424285985482544251) = box30129_9_gram75_run0 :=
  box30129_9_gram75_run0_eq

def box30129_9_gram75 : Tree 12 := .close 13 0x42b8b498b485b285b26582546582984285424285985482544251
private theorem box30129_9_gram75_checked : box30129_9_gram75.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram74_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram75_run (by decide +kernel)

private def box30129_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram74_right.bind (run row30129Orientation.signs 32 0x74507540741040b57195b465756470547063b562b06240624052764265426042504264514051504164507230612042b864b5b28460547063b482406260526142504240515021321064b8b4982194765472544062645260529842504240515021312042b864b5b4852194985491544251))).map Grid.toRows)
private def box30129_9_gram76_run0 : Option (Grid 12) := box30129_9_gram76_run0Rows.map Grid.ofRows
private theorem box30129_9_gram76_run0_eq : (box30129_9_gram74_right.bind (run row30129Orientation.signs 32 0x74507540741040b57195b465756470547063b562b06240624052764265426042504264514051504164507230612042b864b5b28460547063b482406260526142504240515021321064b8b4982194765472544062645260529842504240515021312042b864b5b4852194985491544251)) = box30129_9_gram76_run0 := by decide +kernel

private def box30129_9_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram76_run0.bind (run row30129Orientation.signs 24 0x74507540741040b57195b465756470547063b562b06240624052764265426042504264514051504164507230612042b8))).map Grid.toRows)
private def box30129_9_gram76_run32 : Option (Grid 12) := box30129_9_gram76_run32Rows.map Grid.ofRows
private theorem box30129_9_gram76_run32_eq : (box30129_9_gram76_run0.bind (run row30129Orientation.signs 24 0x74507540741040b57195b465756470547063b562b06240624052764265426042504264514051504164507230612042b8)) = box30129_9_gram76_run32 := by decide +kernel

private theorem box30129_9_gram76_run : box30129_9_gram74_right.bind (run row30129Orientation.signs 56 0x74507540741040b57195b465756470547063b562b06240624052764265426042504264514051504164507230612042b864b5b28460547063b482406260526142504240515021321064b8b4982194765472544062645260529842504240515021312042b864b5b4852194985491544251) = box30129_9_gram76_run32 :=
  run_from_eq row30129Orientation.signs 32 24 0x74507540741040b57195b465756470547063b562b06240624052764265426042504264514051504164507230612042b864b5b28460547063b482406260526142504240515021321064b8b4982194765472544062645260529842504240515021312042b864b5b4852194985491544251 box30129_9_gram76_run0_eq (box30129_9_gram76_run32_eq)

def box30129_9_gram76 : Tree 12 := .close 56 0x74507540741040b57195b465756470547063b562b06240624052764265426042504264514051504164507230612042b864b5b28460547063b482406260526142504240515021321064b8b4982194765472544062645260529842504240515021312042b864b5b4852194985491544251
private theorem box30129_9_gram76_checked : box30129_9_gram76.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram74_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram76_run (by decide +kernel)

def box30129_9_gram74 : Tree 12 := .split 16 0x64b82194b265658242b886b5b265658286b5658286b572a5b485b285a2856582 4 5 (94644550425807) box30129_9_gram75 box30129_9_gram76
private theorem box30129_9_gram74_checked : box30129_9_gram74.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram73_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram74_run box30129_9_gram74_left_eq box30129_9_gram74_right_eq box30129_9_gram75_checked box30129_9_gram76_checked

private def box30129_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram73_right.bind (run row30129Orientation.signs 27 0x65416485618581949184658285628652815261526142425186b5648598b421946582425164b842b8b28686b5b485b285219465828652))).map Grid.toRows)
private def box30129_9_gram77_run0 : Option (Grid 12) := box30129_9_gram77_run0Rows.map Grid.ofRows
private theorem box30129_9_gram77_run0_eq : (box30129_9_gram73_right.bind (run row30129Orientation.signs 27 0x65416485618581949184658285628652815261526142425186b5648598b421946582425164b842b8b28686b5b485b285219465828652)) = box30129_9_gram77_run0 := by decide +kernel

private theorem box30129_9_gram77_run : box30129_9_gram73_right.bind (run row30129Orientation.signs 27 0x65416485618581949184658285628652815261526142425186b5648598b421946582425164b842b8b28686b5b485b285219465828652) = box30129_9_gram77_run0 :=
  box30129_9_gram77_run0_eq

def box30129_9_gram77 : Tree 12 := .close 27 0x65416485618581949184658285628652815261526142425186b5648598b421946582425164b842b8b28686b5b485b285219465828652
private theorem box30129_9_gram77_checked : box30129_9_gram77.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram73_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram77_run (by decide +kernel)

def box30129_9_gram73 : Tree 12 := .split 7 0x42b886b5658286b5b26565828652 5 8 (-53761727039341) box30129_9_gram74 box30129_9_gram77
private theorem box30129_9_gram73_checked : box30129_9_gram73.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram72_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram73_run box30129_9_gram73_left_eq box30129_9_gram73_right_eq box30129_9_gram74_checked box30129_9_gram77_checked

private def box30129_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram72_right.bind (run row30129Orientation.signs 7 0x425121944251219442b8b2656582))).map Grid.toRows)
private def box30129_9_gram78_run0 : Option (Grid 12) := box30129_9_gram78_run0Rows.map Grid.ofRows
private theorem box30129_9_gram78_run0_eq : (box30129_9_gram72_right.bind (run row30129Orientation.signs 7 0x425121944251219442b8b2656582)) = box30129_9_gram78_run0 := by decide +kernel

private theorem box30129_9_gram78_run : box30129_9_gram72_right.bind (run row30129Orientation.signs 7 0x425121944251219442b8b2656582) = box30129_9_gram78_run0 :=
  box30129_9_gram78_run0_eq

private def box30129_9_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram78_run0 0 0 5 8 (-53761727039341) false).map Grid.toRows)
private def box30129_9_gram78_left : Option (Grid 12) := box30129_9_gram78_leftRows.map Grid.ofRows
private theorem box30129_9_gram78_left_eq : splitChild? row30129Orientation.signs box30129_9_gram78_run0 0 0 5 8 (-53761727039341) false = box30129_9_gram78_left := by decide +kernel

private def box30129_9_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram78_run0 0 0 5 8 (-53761727039341) true).map Grid.toRows)
private def box30129_9_gram78_right : Option (Grid 12) := box30129_9_gram78_rightRows.map Grid.ofRows
private theorem box30129_9_gram78_right_eq : splitChild? row30129Orientation.signs box30129_9_gram78_run0 0 0 5 8 (-53761727039341) true = box30129_9_gram78_right := by decide +kernel

private def box30129_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram78_left.bind (run row30129Orientation.signs 21 0xb842425154b842b8b498b265b2846582b562984242b886b2b284425142b8b4982194984242b8b2859852))).map Grid.toRows)
private def box30129_9_gram79_run0 : Option (Grid 12) := box30129_9_gram79_run0Rows.map Grid.ofRows
private theorem box30129_9_gram79_run0_eq : (box30129_9_gram78_left.bind (run row30129Orientation.signs 21 0xb842425154b842b8b498b265b2846582b562984242b886b2b284425142b8b4982194984242b8b2859852)) = box30129_9_gram79_run0 := by decide +kernel

private theorem box30129_9_gram79_run : box30129_9_gram78_left.bind (run row30129Orientation.signs 21 0xb842425154b842b8b498b265b2846582b562984242b886b2b284425142b8b4982194984242b8b2859852) = box30129_9_gram79_run0 :=
  box30129_9_gram79_run0_eq

def box30129_9_gram79 : Tree 12 := .close 21 0xb842425154b842b8b498b265b2846582b562984242b886b2b284425142b8b4982194984242b8b2859852
private theorem box30129_9_gram79_checked : box30129_9_gram79.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram78_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram79_run (by decide +kernel)

private def box30129_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram78_right.bind (run row30129Orientation.signs 9 0xb9849842984142b8b485b285b26565828152))).map Grid.toRows)
private def box30129_9_gram80_run0 : Option (Grid 12) := box30129_9_gram80_run0Rows.map Grid.ofRows
private theorem box30129_9_gram80_run0_eq : (box30129_9_gram78_right.bind (run row30129Orientation.signs 9 0xb9849842984142b8b485b285b26565828152)) = box30129_9_gram80_run0 := by decide +kernel

private theorem box30129_9_gram80_run : box30129_9_gram78_right.bind (run row30129Orientation.signs 9 0xb9849842984142b8b485b285b26565828152) = box30129_9_gram80_run0 :=
  box30129_9_gram80_run0_eq

def box30129_9_gram80 : Tree 12 := .close 9 0xb9849842984142b8b485b285b26565828152
private theorem box30129_9_gram80_checked : box30129_9_gram80.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram78_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram80_run (by decide +kernel)

def box30129_9_gram78 : Tree 12 := .split 7 0x425121944251219442b8b2656582 5 8 (-53761727039341) box30129_9_gram79 box30129_9_gram80
private theorem box30129_9_gram78_checked : box30129_9_gram78.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram72_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram78_run box30129_9_gram78_left_eq box30129_9_gram78_right_eq box30129_9_gram79_checked box30129_9_gram80_checked

def box30129_9_gram72 : Tree 12 := .split 4 0xb48581a475949154 2 8 (-99162175445332) box30129_9_gram73 box30129_9_gram78
private theorem box30129_9_gram72_checked : box30129_9_gram72.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram70_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram72_run box30129_9_gram72_left_eq box30129_9_gram72_right_eq box30129_9_gram73_checked box30129_9_gram78_checked

def box30129_9_gram70 : Tree 12 := .split 0 0x0 4 5 (72287998934570) box30129_9_gram71 box30129_9_gram72
private theorem box30129_9_gram70_checked : box30129_9_gram70.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram58_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram70_run box30129_9_gram70_left_eq box30129_9_gram70_right_eq box30129_9_gram71_checked box30129_9_gram72_checked

def box30129_9_gram58 : Tree 12 := .split 0 0x0 5 8 (-84206047216767) box30129_9_gram59 box30129_9_gram70
theorem box30129_9_gram58_checked : box30129_9_gram58.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram58_run box30129_9_gram58_left_eq box30129_9_gram58_right_eq box30129_9_gram59_checked box30129_9_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
