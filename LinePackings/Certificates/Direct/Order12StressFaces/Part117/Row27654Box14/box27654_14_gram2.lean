module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box14.Bounds

/-! # Gram checks for row 27654 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_14_gram2_run : box27654_14_gram1_left.bind (run row27654Orientation.signs 0 0x0) = box27654_14_gram1_left :=
  run_from_zero row27654Orientation.signs 0 box27654_14_gram1_left

private def box27654_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram1_left 0 0 0 7 (80626329839070) false).map Grid.toRows)
private def box27654_14_gram2_left : Option (Grid 12) := box27654_14_gram2_leftRows.map Grid.ofRows
private theorem box27654_14_gram2_left_eq : splitChild? row27654Orientation.signs box27654_14_gram1_left 0 0 0 7 (80626329839070) false = box27654_14_gram2_left := by decide +kernel

private def box27654_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram1_left 0 0 0 7 (80626329839070) true).map Grid.toRows)
private def box27654_14_gram2_right : Option (Grid 12) := box27654_14_gram2_rightRows.map Grid.ofRows
private theorem box27654_14_gram2_right_eq : splitChild? row27654Orientation.signs box27654_14_gram1_left 0 0 0 7 (80626329839070) true = box27654_14_gram2_right := by decide +kernel

private def box27654_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram2_left.bind (run row27654Orientation.signs 22 0x80b4b084b0747082b072807240818790849098708470b2877082807287908490987097409741918087208072))).map Grid.toRows)
private def box27654_14_gram3_run0 : Option (Grid 12) := box27654_14_gram3_run0Rows.map Grid.ofRows
private theorem box27654_14_gram3_run0_eq : (box27654_14_gram2_left.bind (run row27654Orientation.signs 22 0x80b4b084b0747082b072807240818790849098708470b2877082807287908490987097409741918087208072)) = box27654_14_gram3_run0 := by decide +kernel

private theorem box27654_14_gram3_run : box27654_14_gram2_left.bind (run row27654Orientation.signs 22 0x80b4b084b0747082b072807240818790849098708470b2877082807287908490987097409741918087208072) = box27654_14_gram3_run0 :=
  box27654_14_gram3_run0_eq

def box27654_14_gram3 : Tree 12 := .close 22 0x80b4b084b0747082b072807240818790849098708470b2877082807287908490987097409741918087208072
private theorem box27654_14_gram3_checked : box27654_14_gram3.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram3_run (by decide +kernel)

private theorem box27654_14_gram4_run : box27654_14_gram2_right.bind (run row27654Orientation.signs 0 0x0) = box27654_14_gram2_right :=
  run_from_zero row27654Orientation.signs 0 box27654_14_gram2_right

private def box27654_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram2_right 0 0 1 7 (-130266265089610) false).map Grid.toRows)
private def box27654_14_gram4_left : Option (Grid 12) := box27654_14_gram4_leftRows.map Grid.ofRows
private theorem box27654_14_gram4_left_eq : splitChild? row27654Orientation.signs box27654_14_gram2_right 0 0 1 7 (-130266265089610) false = box27654_14_gram4_left := by decide +kernel

private def box27654_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram2_right 0 0 1 7 (-130266265089610) true).map Grid.toRows)
private def box27654_14_gram4_right : Option (Grid 12) := box27654_14_gram4_rightRows.map Grid.ofRows
private theorem box27654_14_gram4_right_eq : splitChild? row27654Orientation.signs box27654_14_gram2_right 0 0 1 7 (-130266265089610) true = box27654_14_gram4_right := by decide +kernel

private def box27654_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram4_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_14_gram5_run0 : Option (Grid 12) := box27654_14_gram5_run0Rows.map Grid.ofRows
private theorem box27654_14_gram5_run0_eq : (box27654_14_gram4_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_14_gram5_run0 := by decide +kernel

private theorem box27654_14_gram5_run : box27654_14_gram4_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_14_gram5_run0 :=
  box27654_14_gram5_run0_eq

def box27654_14_gram5 : Tree 12 := .close 1 0x7210
private theorem box27654_14_gram5_checked : box27654_14_gram5.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram5_run (by decide +kernel)

private def box27654_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram4_right.bind (run row27654Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27654_14_gram6_run0 : Option (Grid 12) := box27654_14_gram6_run0Rows.map Grid.ofRows
private theorem box27654_14_gram6_run0_eq : (box27654_14_gram4_right.bind (run row27654Orientation.signs 2 0x95415471)) = box27654_14_gram6_run0 := by decide +kernel

private theorem box27654_14_gram6_run : box27654_14_gram4_right.bind (run row27654Orientation.signs 2 0x95415471) = box27654_14_gram6_run0 :=
  box27654_14_gram6_run0_eq

private def box27654_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram6_run0 0 0 0 7 (100355826466958) false).map Grid.toRows)
private def box27654_14_gram6_left : Option (Grid 12) := box27654_14_gram6_leftRows.map Grid.ofRows
private theorem box27654_14_gram6_left_eq : splitChild? row27654Orientation.signs box27654_14_gram6_run0 0 0 0 7 (100355826466958) false = box27654_14_gram6_left := by decide +kernel

private def box27654_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram6_run0 0 0 0 7 (100355826466958) true).map Grid.toRows)
private def box27654_14_gram6_right : Option (Grid 12) := box27654_14_gram6_rightRows.map Grid.ofRows
private theorem box27654_14_gram6_right_eq : splitChild? row27654Orientation.signs box27654_14_gram6_run0 0 0 0 7 (100355826466958) true = box27654_14_gram6_right := by decide +kernel

private def box27654_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram6_left.bind (run row27654Orientation.signs 2 0x91808072))).map Grid.toRows)
private def box27654_14_gram7_run0 : Option (Grid 12) := box27654_14_gram7_run0Rows.map Grid.ofRows
private theorem box27654_14_gram7_run0_eq : (box27654_14_gram6_left.bind (run row27654Orientation.signs 2 0x91808072)) = box27654_14_gram7_run0 := by decide +kernel

private theorem box27654_14_gram7_run : box27654_14_gram6_left.bind (run row27654Orientation.signs 2 0x91808072) = box27654_14_gram7_run0 :=
  box27654_14_gram7_run0_eq

private def box27654_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram7_run0 0 0 1 7 (-113351614617794) false).map Grid.toRows)
private def box27654_14_gram7_left : Option (Grid 12) := box27654_14_gram7_leftRows.map Grid.ofRows
private theorem box27654_14_gram7_left_eq : splitChild? row27654Orientation.signs box27654_14_gram7_run0 0 0 1 7 (-113351614617794) false = box27654_14_gram7_left := by decide +kernel

private def box27654_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram7_run0 0 0 1 7 (-113351614617794) true).map Grid.toRows)
private def box27654_14_gram7_right : Option (Grid 12) := box27654_14_gram7_rightRows.map Grid.ofRows
private theorem box27654_14_gram7_right_eq : splitChild? row27654Orientation.signs box27654_14_gram7_run0 0 0 1 7 (-113351614617794) true = box27654_14_gram7_right := by decide +kernel

private def box27654_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram7_left.bind (run row27654Orientation.signs 32 0x8540541050a9509885b780b7a0b480b4b0a4b08498738072a4b18471a4518741872184b08490a170b54021b7b0a5a0958475b175a0948493b172a052b54285714371b071a451425173415041987043509740954085b7b287b175a175547150719741872121707310))).map Grid.toRows)
private def box27654_14_gram8_run0 : Option (Grid 12) := box27654_14_gram8_run0Rows.map Grid.ofRows
private theorem box27654_14_gram8_run0_eq : (box27654_14_gram7_left.bind (run row27654Orientation.signs 32 0x8540541050a9509885b780b7a0b480b4b0a4b08498738072a4b18471a4518741872184b08490a170b54021b7b0a5a0958475b175a0948493b172a052b54285714371b071a451425173415041987043509740954085b7b287b175a175547150719741872121707310)) = box27654_14_gram8_run0 := by decide +kernel

private def box27654_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram8_run0.bind (run row27654Orientation.signs 20 0x8540541050a9509885b780b7a0b480b4b0a4b08498738072a4b18471a4518741872184b08490a170))).map Grid.toRows)
private def box27654_14_gram8_run32 : Option (Grid 12) := box27654_14_gram8_run32Rows.map Grid.ofRows
private theorem box27654_14_gram8_run32_eq : (box27654_14_gram8_run0.bind (run row27654Orientation.signs 20 0x8540541050a9509885b780b7a0b480b4b0a4b08498738072a4b18471a4518741872184b08490a170)) = box27654_14_gram8_run32 := by decide +kernel

private theorem box27654_14_gram8_run : box27654_14_gram7_left.bind (run row27654Orientation.signs 52 0x8540541050a9509885b780b7a0b480b4b0a4b08498738072a4b18471a4518741872184b08490a170b54021b7b0a5a0958475b175a0948493b172a052b54285714371b071a451425173415041987043509740954085b7b287b175a175547150719741872121707310) = box27654_14_gram8_run32 :=
  run_from_eq row27654Orientation.signs 32 20 0x8540541050a9509885b780b7a0b480b4b0a4b08498738072a4b18471a4518741872184b08490a170b54021b7b0a5a0958475b175a0948493b172a052b54285714371b071a451425173415041987043509740954085b7b287b175a175547150719741872121707310 box27654_14_gram8_run0_eq (box27654_14_gram8_run32_eq)

def box27654_14_gram8 : Tree 12 := .close 52 0x8540541050a9509885b780b7a0b480b4b0a4b08498738072a4b18471a4518741872184b08490a170b54021b7b0a5a0958475b175a0948493b172a052b54285714371b071a451425173415041987043509740954085b7b287b175a175547150719741872121707310
private theorem box27654_14_gram8_checked : box27654_14_gram8.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram8_run (by decide +kernel)

private def box27654_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram7_right.bind (run row27654Orientation.signs 11 0xb287872121b7b287b07143509540b175547150719741))).map Grid.toRows)
private def box27654_14_gram9_run0 : Option (Grid 12) := box27654_14_gram9_run0Rows.map Grid.ofRows
private theorem box27654_14_gram9_run0_eq : (box27654_14_gram7_right.bind (run row27654Orientation.signs 11 0xb287872121b7b287b07143509540b175547150719741)) = box27654_14_gram9_run0 := by decide +kernel

private theorem box27654_14_gram9_run : box27654_14_gram7_right.bind (run row27654Orientation.signs 11 0xb287872121b7b287b07143509540b175547150719741) = box27654_14_gram9_run0 :=
  box27654_14_gram9_run0_eq

private def box27654_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram9_run0 0 0 0 7 (90491078153014) false).map Grid.toRows)
private def box27654_14_gram9_left : Option (Grid 12) := box27654_14_gram9_leftRows.map Grid.ofRows
private theorem box27654_14_gram9_left_eq : splitChild? row27654Orientation.signs box27654_14_gram9_run0 0 0 0 7 (90491078153014) false = box27654_14_gram9_left := by decide +kernel

private def box27654_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram9_run0 0 0 0 7 (90491078153014) true).map Grid.toRows)
private def box27654_14_gram9_right : Option (Grid 12) := box27654_14_gram9_rightRows.map Grid.ofRows
private theorem box27654_14_gram9_right_eq : splitChild? row27654Orientation.signs box27654_14_gram9_run0 0 0 0 7 (90491078153014) true = box27654_14_gram9_right := by decide +kernel

private def box27654_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram9_left.bind (run row27654Orientation.signs 26 0x80b7b084b071874184b0847587908490987085b7807285718721879021b7b287b17584938072879085909870b540b07280729740))).map Grid.toRows)
private def box27654_14_gram10_run0 : Option (Grid 12) := box27654_14_gram10_run0Rows.map Grid.ofRows
private theorem box27654_14_gram10_run0_eq : (box27654_14_gram9_left.bind (run row27654Orientation.signs 26 0x80b7b084b071874184b0847587908490987085b7807285718721879021b7b287b17584938072879085909870b540b07280729740)) = box27654_14_gram10_run0 := by decide +kernel

private theorem box27654_14_gram10_run : box27654_14_gram9_left.bind (run row27654Orientation.signs 26 0x80b7b084b071874184b0847587908490987085b7807285718721879021b7b287b17584938072879085909870b540b07280729740) = box27654_14_gram10_run0 :=
  box27654_14_gram10_run0_eq

def box27654_14_gram10 : Tree 12 := .close 26 0x80b7b084b071874184b0847587908490987085b7807285718721879021b7b287b17584938072879085909870b540b07280729740
private theorem box27654_14_gram10_checked : box27654_14_gram10.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram10_run (by decide +kernel)

private def box27654_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram9_right.bind (run row27654Orientation.signs 17 0xb540b071b1759852b5409253b07253414350954085b7b287b0715071872121707310))).map Grid.toRows)
private def box27654_14_gram11_run0 : Option (Grid 12) := box27654_14_gram11_run0Rows.map Grid.ofRows
private theorem box27654_14_gram11_run0_eq : (box27654_14_gram9_right.bind (run row27654Orientation.signs 17 0xb540b071b1759852b5409253b07253414350954085b7b287b0715071872121707310)) = box27654_14_gram11_run0 := by decide +kernel

private theorem box27654_14_gram11_run : box27654_14_gram9_right.bind (run row27654Orientation.signs 17 0xb540b071b1759852b5409253b07253414350954085b7b287b0715071872121707310) = box27654_14_gram11_run0 :=
  box27654_14_gram11_run0_eq

private def box27654_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram11_run0 0 0 1 7 (-104894289381886) false).map Grid.toRows)
private def box27654_14_gram11_left : Option (Grid 12) := box27654_14_gram11_leftRows.map Grid.ofRows
private theorem box27654_14_gram11_left_eq : splitChild? row27654Orientation.signs box27654_14_gram11_run0 0 0 1 7 (-104894289381886) false = box27654_14_gram11_left := by decide +kernel

private def box27654_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram11_run0 0 0 1 7 (-104894289381886) true).map Grid.toRows)
private def box27654_14_gram11_right : Option (Grid 12) := box27654_14_gram11_rightRows.map Grid.ofRows
private theorem box27654_14_gram11_right_eq : splitChild? row27654Orientation.signs box27654_14_gram11_run0 0 0 1 7 (-104894289381886) true = box27654_14_gram11_right := by decide +kernel

private def box27654_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram11_left.bind (run row27654Orientation.signs 32 0x9580954050a985b7a095a0b490538072a052b071a4518741b541534150414031872184b08490987097409540b175849384325471437150719741b54173413270b17021707310))).map Grid.toRows)
private def box27654_14_gram12_run0 : Option (Grid 12) := box27654_14_gram12_run0Rows.map Grid.ofRows
private theorem box27654_14_gram12_run0_eq : (box27654_14_gram11_left.bind (run row27654Orientation.signs 32 0x9580954050a985b7a095a0b490538072a052b071a4518741b541534150414031872184b08490987097409540b175849384325471437150719741b54173413270b17021707310)) = box27654_14_gram12_run0 := by decide +kernel

private def box27654_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram12_run0.bind (run row27654Orientation.signs 3 0x9580954050a9))).map Grid.toRows)
private def box27654_14_gram12_run32 : Option (Grid 12) := box27654_14_gram12_run32Rows.map Grid.ofRows
private theorem box27654_14_gram12_run32_eq : (box27654_14_gram12_run0.bind (run row27654Orientation.signs 3 0x9580954050a9)) = box27654_14_gram12_run32 := by decide +kernel

private theorem box27654_14_gram12_run : box27654_14_gram11_left.bind (run row27654Orientation.signs 35 0x9580954050a985b7a095a0b490538072a052b071a4518741b541534150414031872184b08490987097409540b175849384325471437150719741b54173413270b17021707310) = box27654_14_gram12_run32 :=
  run_from_eq row27654Orientation.signs 32 3 0x9580954050a985b7a095a0b490538072a052b071a4518741b541534150414031872184b08490987097409540b175849384325471437150719741b54173413270b17021707310 box27654_14_gram12_run0_eq (box27654_14_gram12_run32_eq)

def box27654_14_gram12 : Tree 12 := .close 35 0x9580954050a985b7a095a0b490538072a052b071a4518741b541534150414031872184b08490987097409540b175849384325471437150719741b54173413270b17021707310
private theorem box27654_14_gram12_checked : box27654_14_gram12.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram12_run (by decide +kernel)

private def box27654_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram11_right.bind (run row27654Orientation.signs 32 0xa095a0b4b08495748471849097809580872085b780b7b0849053b07280728741849095809840b54085b780b7b287b084b0728072874184909840b28780728471874184b084909870b5408475859390538432b0718721987032709740954085ba42b721b7b17584939053a8b24371b271a451734153414350b540954021b7b175547150719741))).map Grid.toRows)
private def box27654_14_gram13_run0 : Option (Grid 12) := box27654_14_gram13_run0Rows.map Grid.ofRows
private theorem box27654_14_gram13_run0_eq : (box27654_14_gram11_right.bind (run row27654Orientation.signs 32 0xa095a0b4b08495748471849097809580872085b780b7b0849053b07280728741849095809840b54085b780b7b287b084b0728072874184909840b28780728471874184b084909870b5408475859390538432b0718721987032709740954085ba42b721b7b17584939053a8b24371b271a451734153414350b540954021b7b175547150719741)) = box27654_14_gram13_run0 := by decide +kernel

private def box27654_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram13_run0.bind (run row27654Orientation.signs 32 0xa095a0b4b08495748471849097809580872085b780b7b0849053b07280728741849095809840b54085b780b7b287b084b0728072874184909840b28780728471874184b08490))).map Grid.toRows)
private def box27654_14_gram13_run32 : Option (Grid 12) := box27654_14_gram13_run32Rows.map Grid.ofRows
private theorem box27654_14_gram13_run32_eq : (box27654_14_gram13_run0.bind (run row27654Orientation.signs 32 0xa095a0b4b08495748471849097809580872085b780b7b0849053b07280728741849095809840b54085b780b7b287b084b0728072874184909840b28780728471874184b08490)) = box27654_14_gram13_run32 := by decide +kernel

private def box27654_14_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram13_run32.bind (run row27654Orientation.signs 3 0xa095a0b4b084))).map Grid.toRows)
private def box27654_14_gram13_run64 : Option (Grid 12) := box27654_14_gram13_run64Rows.map Grid.ofRows
private theorem box27654_14_gram13_run64_eq : (box27654_14_gram13_run32.bind (run row27654Orientation.signs 3 0xa095a0b4b084)) = box27654_14_gram13_run64 := by decide +kernel

private theorem box27654_14_gram13_run : box27654_14_gram11_right.bind (run row27654Orientation.signs 67 0xa095a0b4b08495748471849097809580872085b780b7b0849053b07280728741849095809840b54085b780b7b287b084b0728072874184909840b28780728471874184b084909870b5408475859390538432b0718721987032709740954085ba42b721b7b17584939053a8b24371b271a451734153414350b540954021b7b175547150719741) = box27654_14_gram13_run64 :=
  run_from_eq row27654Orientation.signs 32 35 0xa095a0b4b08495748471849097809580872085b780b7b0849053b07280728741849095809840b54085b780b7b287b084b0728072874184909840b28780728471874184b084909870b5408475859390538432b0718721987032709740954085ba42b721b7b17584939053a8b24371b271a451734153414350b540954021b7b175547150719741 box27654_14_gram13_run0_eq (run_from_eq row27654Orientation.signs 32 3 0xa095a0b4b08495748471849097809580872085b780b7b0849053b07280728741849095809840b54085b780b7b287b084b0728072874184909840b28780728471874184b08490 box27654_14_gram13_run32_eq (box27654_14_gram13_run64_eq))

def box27654_14_gram13 : Tree 12 := .close 67 0xa095a0b4b08495748471849097809580872085b780b7b0849053b07280728741849095809840b54085b780b7b287b084b0728072874184909840b28780728471874184b084909870b5408475859390538432b0718721987032709740954085ba42b721b7b17584939053a8b24371b271a451734153414350b540954021b7b175547150719741
private theorem box27654_14_gram13_checked : box27654_14_gram13.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram13_run (by decide +kernel)

def box27654_14_gram11 : Tree 12 := .split 17 0xb540b071b1759852b5409253b07253414350954085b7b287b0715071872121707310 1 7 (-104894289381886) box27654_14_gram12 box27654_14_gram13
private theorem box27654_14_gram11_checked : box27654_14_gram11.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram11_run box27654_14_gram11_left_eq box27654_14_gram11_right_eq box27654_14_gram12_checked box27654_14_gram13_checked

def box27654_14_gram9 : Tree 12 := .split 11 0xb287872121b7b287b07143509540b175547150719741 0 7 (90491078153014) box27654_14_gram10 box27654_14_gram11
private theorem box27654_14_gram9_checked : box27654_14_gram9.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram9_run box27654_14_gram9_left_eq box27654_14_gram9_right_eq box27654_14_gram10_checked box27654_14_gram11_checked

def box27654_14_gram7 : Tree 12 := .split 2 0x91808072 1 7 (-113351614617794) box27654_14_gram8 box27654_14_gram9
private theorem box27654_14_gram7_checked : box27654_14_gram7.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram7_run box27654_14_gram7_left_eq box27654_14_gram7_right_eq box27654_14_gram8_checked box27654_14_gram9_checked

private theorem box27654_14_gram14_run : box27654_14_gram6_right.bind (run row27654Orientation.signs 0 0x0) = box27654_14_gram6_right :=
  run_from_zero row27654Orientation.signs 0 box27654_14_gram6_right

private def box27654_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram6_right 0 0 1 7 (-113351614617794) false).map Grid.toRows)
private def box27654_14_gram14_left : Option (Grid 12) := box27654_14_gram14_leftRows.map Grid.ofRows
private theorem box27654_14_gram14_left_eq : splitChild? row27654Orientation.signs box27654_14_gram6_right 0 0 1 7 (-113351614617794) false = box27654_14_gram14_left := by decide +kernel

private def box27654_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram6_right 0 0 1 7 (-113351614617794) true).map Grid.toRows)
private def box27654_14_gram14_right : Option (Grid 12) := box27654_14_gram14_rightRows.map Grid.ofRows
private theorem box27654_14_gram14_right_eq : splitChild? row27654Orientation.signs box27654_14_gram6_right 0 0 1 7 (-113351614617794) true = box27654_14_gram14_right := by decide +kernel

private def box27654_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram14_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_14_gram15_run0 : Option (Grid 12) := box27654_14_gram15_run0Rows.map Grid.ofRows
private theorem box27654_14_gram15_run0_eq : (box27654_14_gram14_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_14_gram15_run0 := by decide +kernel

private theorem box27654_14_gram15_run : box27654_14_gram14_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_14_gram15_run0 :=
  box27654_14_gram15_run0_eq

def box27654_14_gram15 : Tree 12 := .close 1 0x7210
private theorem box27654_14_gram15_checked : box27654_14_gram15.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram15_run (by decide +kernel)

private def box27654_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram14_right.bind (run row27654Orientation.signs 3 0x435054715071))).map Grid.toRows)
private def box27654_14_gram16_run0 : Option (Grid 12) := box27654_14_gram16_run0Rows.map Grid.ofRows
private theorem box27654_14_gram16_run0_eq : (box27654_14_gram14_right.bind (run row27654Orientation.signs 3 0x435054715071)) = box27654_14_gram16_run0 := by decide +kernel

private theorem box27654_14_gram16_run : box27654_14_gram14_right.bind (run row27654Orientation.signs 3 0x435054715071) = box27654_14_gram16_run0 :=
  box27654_14_gram16_run0_eq

private def box27654_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram16_run0 0 0 0 7 (110220574780902) false).map Grid.toRows)
private def box27654_14_gram16_left : Option (Grid 12) := box27654_14_gram16_leftRows.map Grid.ofRows
private theorem box27654_14_gram16_left_eq : splitChild? row27654Orientation.signs box27654_14_gram16_run0 0 0 0 7 (110220574780902) false = box27654_14_gram16_left := by decide +kernel

private def box27654_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram16_run0 0 0 0 7 (110220574780902) true).map Grid.toRows)
private def box27654_14_gram16_right : Option (Grid 12) := box27654_14_gram16_rightRows.map Grid.ofRows
private theorem box27654_14_gram16_right_eq : splitChild? row27654Orientation.signs box27654_14_gram16_run0 0 0 0 7 (110220574780902) true = box27654_14_gram16_right := by decide +kernel

private def box27654_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram16_left.bind (run row27654Orientation.signs 15 0xb541b175b541b170b175b072843242b7b287849343718721327021707310))).map Grid.toRows)
private def box27654_14_gram17_run0 : Option (Grid 12) := box27654_14_gram17_run0Rows.map Grid.ofRows
private theorem box27654_14_gram17_run0_eq : (box27654_14_gram16_left.bind (run row27654Orientation.signs 15 0xb541b175b541b170b175b072843242b7b287849343718721327021707310)) = box27654_14_gram17_run0 := by decide +kernel

private theorem box27654_14_gram17_run : box27654_14_gram16_left.bind (run row27654Orientation.signs 15 0xb541b175b541b170b175b072843242b7b287849343718721327021707310) = box27654_14_gram17_run0 :=
  box27654_14_gram17_run0_eq

private def box27654_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram17_run0 0 0 1 7 (-104894289381886) false).map Grid.toRows)
private def box27654_14_gram17_left : Option (Grid 12) := box27654_14_gram17_leftRows.map Grid.ofRows
private theorem box27654_14_gram17_left_eq : splitChild? row27654Orientation.signs box27654_14_gram17_run0 0 0 1 7 (-104894289381886) false = box27654_14_gram17_left := by decide +kernel

private def box27654_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram17_run0 0 0 1 7 (-104894289381886) true).map Grid.toRows)
private def box27654_14_gram17_right : Option (Grid 12) := box27654_14_gram17_rightRows.map Grid.ofRows
private theorem box27654_14_gram17_right_eq : splitChild? row27654Orientation.signs box27654_14_gram17_run0 0 0 1 7 (-104894289381886) true = box27654_14_gram17_right := by decide +kernel

private def box27654_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram17_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_14_gram18_run0 : Option (Grid 12) := box27654_14_gram18_run0Rows.map Grid.ofRows
private theorem box27654_14_gram18_run0_eq : (box27654_14_gram17_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_14_gram18_run0 := by decide +kernel

private theorem box27654_14_gram18_run : box27654_14_gram17_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_14_gram18_run0 :=
  box27654_14_gram18_run0_eq

def box27654_14_gram18 : Tree 12 := .close 1 0x7210
private theorem box27654_14_gram18_checked : box27654_14_gram18.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram18_run (by decide +kernel)

private def box27654_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram17_right.bind (run row27654Orientation.signs 32 0x80b4b0a4a09480949053807284b1a451a490a470b170a170b0a950a9a095b175a0b48493b9839053b071a45153414031b32132709840b5409540b175847154714371b07150717341))).map Grid.toRows)
private def box27654_14_gram19_run0 : Option (Grid 12) := box27654_14_gram19_run0Rows.map Grid.ofRows
private theorem box27654_14_gram19_run0_eq : (box27654_14_gram17_right.bind (run row27654Orientation.signs 32 0x80b4b0a4a09480949053807284b1a451a490a470b170a170b0a950a9a095b175a0b48493b9839053b071a45153414031b32132709840b5409540b175847154714371b07150717341)) = box27654_14_gram19_run0 := by decide +kernel

private def box27654_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram19_run0.bind (run row27654Orientation.signs 4 0x80b4b0a4a0948094))).map Grid.toRows)
private def box27654_14_gram19_run32 : Option (Grid 12) := box27654_14_gram19_run32Rows.map Grid.ofRows
private theorem box27654_14_gram19_run32_eq : (box27654_14_gram19_run0.bind (run row27654Orientation.signs 4 0x80b4b0a4a0948094)) = box27654_14_gram19_run32 := by decide +kernel

private theorem box27654_14_gram19_run : box27654_14_gram17_right.bind (run row27654Orientation.signs 36 0x80b4b0a4a09480949053807284b1a451a490a470b170a170b0a950a9a095b175a0b48493b9839053b071a45153414031b32132709840b5409540b175847154714371b07150717341) = box27654_14_gram19_run32 :=
  run_from_eq row27654Orientation.signs 32 4 0x80b4b0a4a09480949053807284b1a451a490a470b170a170b0a950a9a095b175a0b48493b9839053b071a45153414031b32132709840b5409540b175847154714371b07150717341 box27654_14_gram19_run0_eq (box27654_14_gram19_run32_eq)

def box27654_14_gram19 : Tree 12 := .close 36 0x80b4b0a4a09480949053807284b1a451a490a470b170a170b0a950a9a095b175a0b48493b9839053b071a45153414031b32132709840b5409540b175847154714371b07150717341
private theorem box27654_14_gram19_checked : box27654_14_gram19.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram19_run (by decide +kernel)

def box27654_14_gram17 : Tree 12 := .split 15 0xb541b175b541b170b175b072843242b7b287849343718721327021707310 1 7 (-104894289381886) box27654_14_gram18 box27654_14_gram19
private theorem box27654_14_gram17_checked : box27654_14_gram17.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram17_run box27654_14_gram17_left_eq box27654_14_gram17_right_eq box27654_14_gram18_checked box27654_14_gram19_checked

private def box27654_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram16_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_14_gram20_run0 : Option (Grid 12) := box27654_14_gram20_run0Rows.map Grid.ofRows
private theorem box27654_14_gram20_run0_eq : (box27654_14_gram16_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_14_gram20_run0 := by decide +kernel

private theorem box27654_14_gram20_run : box27654_14_gram16_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_14_gram20_run0 :=
  box27654_14_gram20_run0_eq

def box27654_14_gram20 : Tree 12 := .close 1 0x7210
private theorem box27654_14_gram20_checked : box27654_14_gram20.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram20_run (by decide +kernel)

def box27654_14_gram16 : Tree 12 := .split 3 0x435054715071 0 7 (110220574780902) box27654_14_gram17 box27654_14_gram20
private theorem box27654_14_gram16_checked : box27654_14_gram16.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram16_run box27654_14_gram16_left_eq box27654_14_gram16_right_eq box27654_14_gram17_checked box27654_14_gram20_checked

def box27654_14_gram14 : Tree 12 := .split 0 0x0 1 7 (-113351614617794) box27654_14_gram15 box27654_14_gram16
private theorem box27654_14_gram14_checked : box27654_14_gram14.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram14_run box27654_14_gram14_left_eq box27654_14_gram14_right_eq box27654_14_gram15_checked box27654_14_gram16_checked

def box27654_14_gram6 : Tree 12 := .split 2 0x95415471 0 7 (100355826466958) box27654_14_gram7 box27654_14_gram14
private theorem box27654_14_gram6_checked : box27654_14_gram6.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram6_run box27654_14_gram6_left_eq box27654_14_gram6_right_eq box27654_14_gram7_checked box27654_14_gram14_checked

def box27654_14_gram4 : Tree 12 := .split 0 0x0 1 7 (-130266265089610) box27654_14_gram5 box27654_14_gram6
private theorem box27654_14_gram4_checked : box27654_14_gram4.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram4_run box27654_14_gram4_left_eq box27654_14_gram4_right_eq box27654_14_gram5_checked box27654_14_gram6_checked

def box27654_14_gram2 : Tree 12 := .split 0 0x0 0 7 (80626329839070) box27654_14_gram3 box27654_14_gram4
theorem box27654_14_gram2_checked : box27654_14_gram2.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram2_run box27654_14_gram2_left_eq box27654_14_gram2_right_eq box27654_14_gram3_checked box27654_14_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
