module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box13.Bounds

/-! # Gram checks for row 27654 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_13_gram2_run : box27654_13_gram1_left.bind (run row27654Orientation.signs 0 0x0) = box27654_13_gram1_left :=
  run_from_zero row27654Orientation.signs 0 box27654_13_gram1_left

private def box27654_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram1_left 0 0 0 7 (78980153378886) false).map Grid.toRows)
private def box27654_13_gram2_left : Option (Grid 12) := box27654_13_gram2_leftRows.map Grid.ofRows
private theorem box27654_13_gram2_left_eq : splitChild? row27654Orientation.signs box27654_13_gram1_left 0 0 0 7 (78980153378886) false = box27654_13_gram2_left := by decide +kernel

private def box27654_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram1_left 0 0 0 7 (78980153378886) true).map Grid.toRows)
private def box27654_13_gram2_right : Option (Grid 12) := box27654_13_gram2_rightRows.map Grid.ofRows
private theorem box27654_13_gram2_right_eq : splitChild? row27654Orientation.signs box27654_13_gram1_left 0 0 0 7 (78980153378886) true = box27654_13_gram2_right := by decide +kernel

private def box27654_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram2_left.bind (run row27654Orientation.signs 16 0xb084b082b072408184908470b287807287908490987097409741918087208072))).map Grid.toRows)
private def box27654_13_gram3_run0 : Option (Grid 12) := box27654_13_gram3_run0Rows.map Grid.ofRows
private theorem box27654_13_gram3_run0_eq : (box27654_13_gram2_left.bind (run row27654Orientation.signs 16 0xb084b082b072408184908470b287807287908490987097409741918087208072)) = box27654_13_gram3_run0 := by decide +kernel

private theorem box27654_13_gram3_run : box27654_13_gram2_left.bind (run row27654Orientation.signs 16 0xb084b082b072408184908470b287807287908490987097409741918087208072) = box27654_13_gram3_run0 :=
  box27654_13_gram3_run0_eq

def box27654_13_gram3 : Tree 12 := .close 16 0xb084b082b072408184908470b287807287908490987097409741918087208072
private theorem box27654_13_gram3_checked : box27654_13_gram3.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box27654_13_gram3_run (by decide +kernel)

private theorem box27654_13_gram4_run : box27654_13_gram2_right.bind (run row27654Orientation.signs 0 0x0) = box27654_13_gram2_right :=
  run_from_zero row27654Orientation.signs 0 box27654_13_gram2_right

private def box27654_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram2_right 0 0 1 7 (-131712891055375) false).map Grid.toRows)
private def box27654_13_gram4_left : Option (Grid 12) := box27654_13_gram4_leftRows.map Grid.ofRows
private theorem box27654_13_gram4_left_eq : splitChild? row27654Orientation.signs box27654_13_gram2_right 0 0 1 7 (-131712891055375) false = box27654_13_gram4_left := by decide +kernel

private def box27654_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram2_right 0 0 1 7 (-131712891055375) true).map Grid.toRows)
private def box27654_13_gram4_right : Option (Grid 12) := box27654_13_gram4_rightRows.map Grid.ofRows
private theorem box27654_13_gram4_right_eq : splitChild? row27654Orientation.signs box27654_13_gram2_right 0 0 1 7 (-131712891055375) true = box27654_13_gram4_right := by decide +kernel

private def box27654_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram4_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_13_gram5_run0 : Option (Grid 12) := box27654_13_gram5_run0Rows.map Grid.ofRows
private theorem box27654_13_gram5_run0_eq : (box27654_13_gram4_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_13_gram5_run0 := by decide +kernel

private theorem box27654_13_gram5_run : box27654_13_gram4_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_13_gram5_run0 :=
  box27654_13_gram5_run0_eq

def box27654_13_gram5 : Tree 12 := .close 1 0x7210
private theorem box27654_13_gram5_checked : box27654_13_gram5.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box27654_13_gram5_run (by decide +kernel)

private def box27654_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram4_right.bind (run row27654Orientation.signs 3 0x9541b1755471))).map Grid.toRows)
private def box27654_13_gram6_run0 : Option (Grid 12) := box27654_13_gram6_run0Rows.map Grid.ofRows
private theorem box27654_13_gram6_run0_eq : (box27654_13_gram4_right.bind (run row27654Orientation.signs 3 0x9541b1755471)) = box27654_13_gram6_run0 := by decide +kernel

private theorem box27654_13_gram6_run : box27654_13_gram4_right.bind (run row27654Orientation.signs 3 0x9541b1755471) = box27654_13_gram6_run0 :=
  box27654_13_gram6_run0_eq

private def box27654_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram6_run0 0 0 0 7 (99139061635033) false).map Grid.toRows)
private def box27654_13_gram6_left : Option (Grid 12) := box27654_13_gram6_leftRows.map Grid.ofRows
private theorem box27654_13_gram6_left_eq : splitChild? row27654Orientation.signs box27654_13_gram6_run0 0 0 0 7 (99139061635033) false = box27654_13_gram6_left := by decide +kernel

private def box27654_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram6_run0 0 0 0 7 (99139061635033) true).map Grid.toRows)
private def box27654_13_gram6_right : Option (Grid 12) := box27654_13_gram6_rightRows.map Grid.ofRows
private theorem box27654_13_gram6_right_eq : splitChild? row27654Orientation.signs box27654_13_gram6_run0 0 0 0 7 (99139061635033) true = box27654_13_gram6_right := by decide +kernel

private def box27654_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram6_left.bind (run row27654Orientation.signs 6 0xb0729180b287807287212170))).map Grid.toRows)
private def box27654_13_gram7_run0 : Option (Grid 12) := box27654_13_gram7_run0Rows.map Grid.ofRows
private theorem box27654_13_gram7_run0_eq : (box27654_13_gram6_left.bind (run row27654Orientation.signs 6 0xb0729180b287807287212170)) = box27654_13_gram7_run0 := by decide +kernel

private theorem box27654_13_gram7_run : box27654_13_gram6_left.bind (run row27654Orientation.signs 6 0xb0729180b287807287212170) = box27654_13_gram7_run0 :=
  box27654_13_gram7_run0_eq

private def box27654_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram7_run0 0 0 1 7 (-114374457896534) false).map Grid.toRows)
private def box27654_13_gram7_left : Option (Grid 12) := box27654_13_gram7_leftRows.map Grid.ofRows
private theorem box27654_13_gram7_left_eq : splitChild? row27654Orientation.signs box27654_13_gram7_run0 0 0 1 7 (-114374457896534) false = box27654_13_gram7_left := by decide +kernel

private def box27654_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram7_run0 0 0 1 7 (-114374457896534) true).map Grid.toRows)
private def box27654_13_gram7_right : Option (Grid 12) := box27654_13_gram7_rightRows.map Grid.ofRows
private theorem box27654_13_gram7_right_eq : splitChild? row27654Orientation.signs box27654_13_gram7_run0 0 0 1 7 (-114374457896534) true = box27654_13_gram7_right := by decide +kernel

private def box27654_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram7_left.bind (run row27654Orientation.signs 32 0x9054905395a0954050a9a0b4b08484939873b071a451872184909870a17021b7a095b175a0948493b5424371b271a451425173415341504143509740954042b721b7b287b175a175547150719741b5418721b17021707310))).map Grid.toRows)
private def box27654_13_gram8_run0 : Option (Grid 12) := box27654_13_gram8_run0Rows.map Grid.ofRows
private theorem box27654_13_gram8_run0_eq : (box27654_13_gram7_left.bind (run row27654Orientation.signs 32 0x9054905395a0954050a9a0b4b08484939873b071a451872184909870a17021b7a095b175a0948493b5424371b271a451425173415341504143509740954042b721b7b287b175a175547150719741b5418721b17021707310)) = box27654_13_gram8_run0 := by decide +kernel

private def box27654_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram8_run0.bind (run row27654Orientation.signs 12 0x9054905395a0954050a9a0b4b08484939873b071a4518721))).map Grid.toRows)
private def box27654_13_gram8_run32 : Option (Grid 12) := box27654_13_gram8_run32Rows.map Grid.ofRows
private theorem box27654_13_gram8_run32_eq : (box27654_13_gram8_run0.bind (run row27654Orientation.signs 12 0x9054905395a0954050a9a0b4b08484939873b071a4518721)) = box27654_13_gram8_run32 := by decide +kernel

private theorem box27654_13_gram8_run : box27654_13_gram7_left.bind (run row27654Orientation.signs 44 0x9054905395a0954050a9a0b4b08484939873b071a451872184909870a17021b7a095b175a0948493b5424371b271a451425173415341504143509740954042b721b7b287b175a175547150719741b5418721b17021707310) = box27654_13_gram8_run32 :=
  run_from_eq row27654Orientation.signs 32 12 0x9054905395a0954050a9a0b4b08484939873b071a451872184909870a17021b7a095b175a0948493b5424371b271a451425173415341504143509740954042b721b7b287b175a175547150719741b5418721b17021707310 box27654_13_gram8_run0_eq (box27654_13_gram8_run32_eq)

def box27654_13_gram8 : Tree 12 := .close 44 0x9054905395a0954050a9a0b4b08484939873b071a451872184909870a17021b7a095b175a0948493b5424371b271a451425173415341504143509740954042b721b7b287b175a175547150719741b5418721b17021707310
private theorem box27654_13_gram8_checked : box27654_13_gram8.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box27654_13_gram8_run (by decide +kernel)

private def box27654_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram7_right.bind (run row27654Orientation.signs 5 0x95408471547150719741))).map Grid.toRows)
private def box27654_13_gram9_run0 : Option (Grid 12) := box27654_13_gram9_run0Rows.map Grid.ofRows
private theorem box27654_13_gram9_run0_eq : (box27654_13_gram7_right.bind (run row27654Orientation.signs 5 0x95408471547150719741)) = box27654_13_gram9_run0 := by decide +kernel

private theorem box27654_13_gram9_run : box27654_13_gram7_right.bind (run row27654Orientation.signs 5 0x95408471547150719741) = box27654_13_gram9_run0 :=
  box27654_13_gram9_run0_eq

private def box27654_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram9_run0 0 0 0 7 (89059607506959) false).map Grid.toRows)
private def box27654_13_gram9_left : Option (Grid 12) := box27654_13_gram9_leftRows.map Grid.ofRows
private theorem box27654_13_gram9_left_eq : splitChild? row27654Orientation.signs box27654_13_gram9_run0 0 0 0 7 (89059607506959) false = box27654_13_gram9_left := by decide +kernel

private def box27654_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram9_run0 0 0 0 7 (89059607506959) true).map Grid.toRows)
private def box27654_13_gram9_right : Option (Grid 12) := box27654_13_gram9_rightRows.map Grid.ofRows
private theorem box27654_13_gram9_right_eq : splitChild? row27654Orientation.signs box27654_13_gram9_run0 0 0 0 7 (89059607506959) true = box27654_13_gram9_right := by decide +kernel

private def box27654_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram9_left.bind (run row27654Orientation.signs 24 0x80b7b08484909870847580728571b07187908490872085b7b1758072879085909870b5408720b0728072879098709740))).map Grid.toRows)
private def box27654_13_gram10_run0 : Option (Grid 12) := box27654_13_gram10_run0Rows.map Grid.ofRows
private theorem box27654_13_gram10_run0_eq : (box27654_13_gram9_left.bind (run row27654Orientation.signs 24 0x80b7b08484909870847580728571b07187908490872085b7b1758072879085909870b5408720b0728072879098709740)) = box27654_13_gram10_run0 := by decide +kernel

private theorem box27654_13_gram10_run : box27654_13_gram9_left.bind (run row27654Orientation.signs 24 0x80b7b08484909870847580728571b07187908490872085b7b1758072879085909870b5408720b0728072879098709740) = box27654_13_gram10_run0 :=
  box27654_13_gram10_run0_eq

def box27654_13_gram10 : Tree 12 := .close 24 0x80b7b08484909870847580728571b07187908490872085b7b1758072879085909870b5408720b0728072879098709740
private theorem box27654_13_gram10_checked : box27654_13_gram10.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box27654_13_gram10_run (by decide +kernel)

private def box27654_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram9_right.bind (run row27654Orientation.signs 10 0xb175b07273414350b540b2875071872121707310))).map Grid.toRows)
private def box27654_13_gram11_run0 : Option (Grid 12) := box27654_13_gram11_run0Rows.map Grid.ofRows
private theorem box27654_13_gram11_run0_eq : (box27654_13_gram9_right.bind (run row27654Orientation.signs 10 0xb175b07273414350b540b2875071872121707310)) = box27654_13_gram11_run0 := by decide +kernel

private theorem box27654_13_gram11_run : box27654_13_gram9_right.bind (run row27654Orientation.signs 10 0xb175b07273414350b540b2875071872121707310) = box27654_13_gram11_run0 :=
  box27654_13_gram11_run0_eq

private def box27654_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram11_run0 0 0 1 7 (-105705241317114) false).map Grid.toRows)
private def box27654_13_gram11_left : Option (Grid 12) := box27654_13_gram11_leftRows.map Grid.ofRows
private theorem box27654_13_gram11_left_eq : splitChild? row27654Orientation.signs box27654_13_gram11_run0 0 0 1 7 (-105705241317114) false = box27654_13_gram11_left := by decide +kernel

private def box27654_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram11_run0 0 0 1 7 (-105705241317114) true).map Grid.toRows)
private def box27654_13_gram11_right : Option (Grid 12) := box27654_13_gram11_rightRows.map Grid.ofRows
private theorem box27654_13_gram11_right_eq : splitChild? row27654Orientation.signs box27654_13_gram11_run0 0 0 1 7 (-105705241317114) true = box27654_13_gram11_right := by decide +kernel

private def box27654_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram11_left.bind (run row27654Orientation.signs 25 0x985398529580927085b78741534184b08590849098709740b54095408493843254714371b071507197418721327021707310))).map Grid.toRows)
private def box27654_13_gram12_run0 : Option (Grid 12) := box27654_13_gram12_run0Rows.map Grid.ofRows
private theorem box27654_13_gram12_run0_eq : (box27654_13_gram11_left.bind (run row27654Orientation.signs 25 0x985398529580927085b78741534184b08590849098709740b54095408493843254714371b071507197418721327021707310)) = box27654_13_gram12_run0 := by decide +kernel

private theorem box27654_13_gram12_run : box27654_13_gram11_left.bind (run row27654Orientation.signs 25 0x985398529580927085b78741534184b08590849098709740b54095408493843254714371b071507197418721327021707310) = box27654_13_gram12_run0 :=
  box27654_13_gram12_run0_eq

def box27654_13_gram12 : Tree 12 := .close 25 0x985398529580927085b78741534184b08590849098709740b54095408493843254714371b071507197418721327021707310
private theorem box27654_13_gram12_checked : box27654_13_gram12.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box27654_13_gram12_run (by decide +kernel)

private def box27654_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram11_right.bind (run row27654Orientation.signs 32 0x70b880b780b4b084b07280728471874184909840872080b7b287b084b07280728471874187218490984021b7b287807284718741872184b08490987021b78475b17585938721b54085baa8b28432b271b071534142b721b7b1758493437173419870327043509740b54095405471b07150719741))).map Grid.toRows)
private def box27654_13_gram13_run0 : Option (Grid 12) := box27654_13_gram13_run0Rows.map Grid.ofRows
private theorem box27654_13_gram13_run0_eq : (box27654_13_gram11_right.bind (run row27654Orientation.signs 32 0x70b880b780b4b084b07280728471874184909840872080b7b287b084b07280728471874187218490984021b7b287807284718741872184b08490987021b78475b17585938721b54085baa8b28432b271b071534142b721b7b1758493437173419870327043509740b54095405471b07150719741)) = box27654_13_gram13_run0 := by decide +kernel

private def box27654_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram13_run0.bind (run row27654Orientation.signs 26 0x70b880b780b4b084b07280728471874184909840872080b7b287b084b07280728471874187218490984021b7b287807284718741))).map Grid.toRows)
private def box27654_13_gram13_run32 : Option (Grid 12) := box27654_13_gram13_run32Rows.map Grid.ofRows
private theorem box27654_13_gram13_run32_eq : (box27654_13_gram13_run0.bind (run row27654Orientation.signs 26 0x70b880b780b4b084b07280728471874184909840872080b7b287b084b07280728471874187218490984021b7b287807284718741)) = box27654_13_gram13_run32 := by decide +kernel

private theorem box27654_13_gram13_run : box27654_13_gram11_right.bind (run row27654Orientation.signs 58 0x70b880b780b4b084b07280728471874184909840872080b7b287b084b07280728471874187218490984021b7b287807284718741872184b08490987021b78475b17585938721b54085baa8b28432b271b071534142b721b7b1758493437173419870327043509740b54095405471b07150719741) = box27654_13_gram13_run32 :=
  run_from_eq row27654Orientation.signs 32 26 0x70b880b780b4b084b07280728471874184909840872080b7b287b084b07280728471874187218490984021b7b287807284718741872184b08490987021b78475b17585938721b54085baa8b28432b271b071534142b721b7b1758493437173419870327043509740b54095405471b07150719741 box27654_13_gram13_run0_eq (box27654_13_gram13_run32_eq)

def box27654_13_gram13 : Tree 12 := .close 58 0x70b880b780b4b084b07280728471874184909840872080b7b287b084b07280728471874187218490984021b7b287807284718741872184b08490987021b78475b17585938721b54085baa8b28432b271b071534142b721b7b1758493437173419870327043509740b54095405471b07150719741
private theorem box27654_13_gram13_checked : box27654_13_gram13.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box27654_13_gram13_run (by decide +kernel)

def box27654_13_gram11 : Tree 12 := .split 10 0xb175b07273414350b540b2875071872121707310 1 7 (-105705241317114) box27654_13_gram12 box27654_13_gram13
private theorem box27654_13_gram11_checked : box27654_13_gram11.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box27654_13_gram11_run box27654_13_gram11_left_eq box27654_13_gram11_right_eq box27654_13_gram12_checked box27654_13_gram13_checked

def box27654_13_gram9 : Tree 12 := .split 5 0x95408471547150719741 0 7 (89059607506959) box27654_13_gram10 box27654_13_gram11
private theorem box27654_13_gram9_checked : box27654_13_gram9.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box27654_13_gram9_run box27654_13_gram9_left_eq box27654_13_gram9_right_eq box27654_13_gram10_checked box27654_13_gram11_checked

def box27654_13_gram7 : Tree 12 := .split 6 0xb0729180b287807287212170 1 7 (-114374457896534) box27654_13_gram8 box27654_13_gram9
private theorem box27654_13_gram7_checked : box27654_13_gram7.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box27654_13_gram7_run box27654_13_gram7_left_eq box27654_13_gram7_right_eq box27654_13_gram8_checked box27654_13_gram9_checked

private theorem box27654_13_gram14_run : box27654_13_gram6_right.bind (run row27654Orientation.signs 0 0x0) = box27654_13_gram6_right :=
  run_from_zero row27654Orientation.signs 0 box27654_13_gram6_right

private def box27654_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram6_right 0 0 1 7 (-114374457896534) false).map Grid.toRows)
private def box27654_13_gram14_left : Option (Grid 12) := box27654_13_gram14_leftRows.map Grid.ofRows
private theorem box27654_13_gram14_left_eq : splitChild? row27654Orientation.signs box27654_13_gram6_right 0 0 1 7 (-114374457896534) false = box27654_13_gram14_left := by decide +kernel

private def box27654_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram6_right 0 0 1 7 (-114374457896534) true).map Grid.toRows)
private def box27654_13_gram14_right : Option (Grid 12) := box27654_13_gram14_rightRows.map Grid.ofRows
private theorem box27654_13_gram14_right_eq : splitChild? row27654Orientation.signs box27654_13_gram6_right 0 0 1 7 (-114374457896534) true = box27654_13_gram14_right := by decide +kernel

private def box27654_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram14_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_13_gram15_run0 : Option (Grid 12) := box27654_13_gram15_run0Rows.map Grid.ofRows
private theorem box27654_13_gram15_run0_eq : (box27654_13_gram14_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_13_gram15_run0 := by decide +kernel

private theorem box27654_13_gram15_run : box27654_13_gram14_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_13_gram15_run0 :=
  box27654_13_gram15_run0_eq

def box27654_13_gram15 : Tree 12 := .close 1 0x7210
private theorem box27654_13_gram15_checked : box27654_13_gram15.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box27654_13_gram15_run (by decide +kernel)

private def box27654_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram14_right.bind (run row27654Orientation.signs 3 0x435054715071))).map Grid.toRows)
private def box27654_13_gram16_run0 : Option (Grid 12) := box27654_13_gram16_run0Rows.map Grid.ofRows
private theorem box27654_13_gram16_run0_eq : (box27654_13_gram14_right.bind (run row27654Orientation.signs 3 0x435054715071)) = box27654_13_gram16_run0 := by decide +kernel

private theorem box27654_13_gram16_run : box27654_13_gram14_right.bind (run row27654Orientation.signs 3 0x435054715071) = box27654_13_gram16_run0 :=
  box27654_13_gram16_run0_eq

private def box27654_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram16_run0 0 0 0 7 (109218515763106) false).map Grid.toRows)
private def box27654_13_gram16_left : Option (Grid 12) := box27654_13_gram16_leftRows.map Grid.ofRows
private theorem box27654_13_gram16_left_eq : splitChild? row27654Orientation.signs box27654_13_gram16_run0 0 0 0 7 (109218515763106) false = box27654_13_gram16_left := by decide +kernel

private def box27654_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram16_run0 0 0 0 7 (109218515763106) true).map Grid.toRows)
private def box27654_13_gram16_right : Option (Grid 12) := box27654_13_gram16_rightRows.map Grid.ofRows
private theorem box27654_13_gram16_right_eq : splitChild? row27654Orientation.signs box27654_13_gram16_run0 0 0 0 7 (109218515763106) true = box27654_13_gram16_right := by decide +kernel

private def box27654_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram16_left.bind (run row27654Orientation.signs 6 0xb540b072b287b07187212170))).map Grid.toRows)
private def box27654_13_gram17_run0 : Option (Grid 12) := box27654_13_gram17_run0Rows.map Grid.ofRows
private theorem box27654_13_gram17_run0_eq : (box27654_13_gram16_left.bind (run row27654Orientation.signs 6 0xb540b072b287b07187212170)) = box27654_13_gram17_run0 := by decide +kernel

private theorem box27654_13_gram17_run : box27654_13_gram16_left.bind (run row27654Orientation.signs 6 0xb540b072b287b07187212170) = box27654_13_gram17_run0 :=
  box27654_13_gram17_run0_eq

private def box27654_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram17_run0 0 0 1 7 (-105705241317114) false).map Grid.toRows)
private def box27654_13_gram17_left : Option (Grid 12) := box27654_13_gram17_leftRows.map Grid.ofRows
private theorem box27654_13_gram17_left_eq : splitChild? row27654Orientation.signs box27654_13_gram17_run0 0 0 1 7 (-105705241317114) false = box27654_13_gram17_left := by decide +kernel

private def box27654_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram17_run0 0 0 1 7 (-105705241317114) true).map Grid.toRows)
private def box27654_13_gram17_right : Option (Grid 12) := box27654_13_gram17_rightRows.map Grid.ofRows
private theorem box27654_13_gram17_right_eq : splitChild? row27654Orientation.signs box27654_13_gram17_run0 0 0 1 7 (-105705241317114) true = box27654_13_gram17_right := by decide +kernel

private def box27654_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram17_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_13_gram18_run0 : Option (Grid 12) := box27654_13_gram18_run0Rows.map Grid.ofRows
private theorem box27654_13_gram18_run0_eq : (box27654_13_gram17_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_13_gram18_run0 := by decide +kernel

private theorem box27654_13_gram18_run : box27654_13_gram17_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_13_gram18_run0 :=
  box27654_13_gram18_run0_eq

def box27654_13_gram18 : Tree 12 := .close 1 0x7210
private theorem box27654_13_gram18_checked : box27654_13_gram18.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box27654_13_gram18_run (by decide +kernel)

private def box27654_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram17_right.bind (run row27654Orientation.signs 18 0x41a5a175a7b4a154a451a490a170a495a095a0b49053b071a45153419540b17554715071))).map Grid.toRows)
private def box27654_13_gram19_run0 : Option (Grid 12) := box27654_13_gram19_run0Rows.map Grid.ofRows
private theorem box27654_13_gram19_run0_eq : (box27654_13_gram17_right.bind (run row27654Orientation.signs 18 0x41a5a175a7b4a154a451a490a170a495a095a0b49053b071a45153419540b17554715071)) = box27654_13_gram19_run0 := by decide +kernel

private theorem box27654_13_gram19_run : box27654_13_gram17_right.bind (run row27654Orientation.signs 18 0x41a5a175a7b4a154a451a490a170a495a095a0b49053b071a45153419540b17554715071) = box27654_13_gram19_run0 :=
  box27654_13_gram19_run0_eq

def box27654_13_gram19 : Tree 12 := .close 18 0x41a5a175a7b4a154a451a490a170a495a095a0b49053b071a45153419540b17554715071
private theorem box27654_13_gram19_checked : box27654_13_gram19.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box27654_13_gram19_run (by decide +kernel)

def box27654_13_gram17 : Tree 12 := .split 6 0xb540b072b287b07187212170 1 7 (-105705241317114) box27654_13_gram18 box27654_13_gram19
private theorem box27654_13_gram17_checked : box27654_13_gram17.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box27654_13_gram17_run box27654_13_gram17_left_eq box27654_13_gram17_right_eq box27654_13_gram18_checked box27654_13_gram19_checked

private def box27654_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram16_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_13_gram20_run0 : Option (Grid 12) := box27654_13_gram20_run0Rows.map Grid.ofRows
private theorem box27654_13_gram20_run0_eq : (box27654_13_gram16_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_13_gram20_run0 := by decide +kernel

private theorem box27654_13_gram20_run : box27654_13_gram16_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_13_gram20_run0 :=
  box27654_13_gram20_run0_eq

def box27654_13_gram20 : Tree 12 := .close 1 0x7210
private theorem box27654_13_gram20_checked : box27654_13_gram20.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box27654_13_gram20_run (by decide +kernel)

def box27654_13_gram16 : Tree 12 := .split 3 0x435054715071 0 7 (109218515763106) box27654_13_gram17 box27654_13_gram20
private theorem box27654_13_gram16_checked : box27654_13_gram16.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box27654_13_gram16_run box27654_13_gram16_left_eq box27654_13_gram16_right_eq box27654_13_gram17_checked box27654_13_gram20_checked

def box27654_13_gram14 : Tree 12 := .split 0 0x0 1 7 (-114374457896534) box27654_13_gram15 box27654_13_gram16
private theorem box27654_13_gram14_checked : box27654_13_gram14.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box27654_13_gram14_run box27654_13_gram14_left_eq box27654_13_gram14_right_eq box27654_13_gram15_checked box27654_13_gram16_checked

def box27654_13_gram6 : Tree 12 := .split 3 0x9541b1755471 0 7 (99139061635033) box27654_13_gram7 box27654_13_gram14
private theorem box27654_13_gram6_checked : box27654_13_gram6.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box27654_13_gram6_run box27654_13_gram6_left_eq box27654_13_gram6_right_eq box27654_13_gram7_checked box27654_13_gram14_checked

def box27654_13_gram4 : Tree 12 := .split 0 0x0 1 7 (-131712891055375) box27654_13_gram5 box27654_13_gram6
private theorem box27654_13_gram4_checked : box27654_13_gram4.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27654_13_gram4_run box27654_13_gram4_left_eq box27654_13_gram4_right_eq box27654_13_gram5_checked box27654_13_gram6_checked

def box27654_13_gram2 : Tree 12 := .split 0 0x0 0 7 (78980153378886) box27654_13_gram3 box27654_13_gram4
theorem box27654_13_gram2_checked : box27654_13_gram2.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27654_13_gram2_run box27654_13_gram2_left_eq box27654_13_gram2_right_eq box27654_13_gram3_checked box27654_13_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
