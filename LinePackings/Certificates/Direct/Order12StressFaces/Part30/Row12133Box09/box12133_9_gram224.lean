module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds

/-! # Gram checks for row 12133 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_9_gram224_run : box12133_9_gram223_left.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram223_left :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram223_left

private def box12133_9_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram223_left 0 0 1 10 (161441033371359) false).map Grid.toRows)
private def box12133_9_gram224_left : Option (Grid 12) := box12133_9_gram224_leftRows.map Grid.ofRows
private theorem box12133_9_gram224_left_eq : splitChild? row12133Orientation.signs box12133_9_gram223_left 0 0 1 10 (161441033371359) false = box12133_9_gram224_left := by decide +kernel

private def box12133_9_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram223_left 0 0 1 10 (161441033371359) true).map Grid.toRows)
private def box12133_9_gram224_right : Option (Grid 12) := box12133_9_gram224_rightRows.map Grid.ofRows
private theorem box12133_9_gram224_right_eq : splitChild? row12133Orientation.signs box12133_9_gram223_left 0 0 1 10 (161441033371359) true = box12133_9_gram224_right := by decide +kernel

private theorem box12133_9_gram225_run : box12133_9_gram224_left.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram224_left :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram224_left

private def box12133_9_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram224_left 0 0 1 8 (72551732516032) false).map Grid.toRows)
private def box12133_9_gram225_left : Option (Grid 12) := box12133_9_gram225_leftRows.map Grid.ofRows
private theorem box12133_9_gram225_left_eq : splitChild? row12133Orientation.signs box12133_9_gram224_left 0 0 1 8 (72551732516032) false = box12133_9_gram225_left := by decide +kernel

private def box12133_9_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram224_left 0 0 1 8 (72551732516032) true).map Grid.toRows)
private def box12133_9_gram225_right : Option (Grid 12) := box12133_9_gram225_rightRows.map Grid.ofRows
private theorem box12133_9_gram225_right_eq : splitChild? row12133Orientation.signs box12133_9_gram224_left 0 0 1 8 (72551732516032) true = box12133_9_gram225_right := by decide +kernel

private def box12133_9_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram225_left.bind (run row12133Orientation.signs 4 0x96b8867161838731))).map Grid.toRows)
private def box12133_9_gram226_run0 : Option (Grid 12) := box12133_9_gram226_run0Rows.map Grid.ofRows
private theorem box12133_9_gram226_run0_eq : (box12133_9_gram225_left.bind (run row12133Orientation.signs 4 0x96b8867161838731)) = box12133_9_gram226_run0 := by decide +kernel

private theorem box12133_9_gram226_run : box12133_9_gram225_left.bind (run row12133Orientation.signs 4 0x96b8867161838731) = box12133_9_gram226_run0 :=
  box12133_9_gram226_run0_eq

private def box12133_9_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram226_run0 0 0 4 8 (61625195447456) false).map Grid.toRows)
private def box12133_9_gram226_left : Option (Grid 12) := box12133_9_gram226_leftRows.map Grid.ofRows
private theorem box12133_9_gram226_left_eq : splitChild? row12133Orientation.signs box12133_9_gram226_run0 0 0 4 8 (61625195447456) false = box12133_9_gram226_left := by decide +kernel

private def box12133_9_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram226_run0 0 0 4 8 (61625195447456) true).map Grid.toRows)
private def box12133_9_gram226_right : Option (Grid 12) := box12133_9_gram226_rightRows.map Grid.ofRows
private theorem box12133_9_gram226_right_eq : splitChild? row12133Orientation.signs box12133_9_gram226_run0 0 0 4 8 (61625195447456) true = box12133_9_gram226_right := by decide +kernel

private def box12133_9_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram226_left.bind (run row12133Orientation.signs 5 0xb580b0844310b4984081))).map Grid.toRows)
private def box12133_9_gram227_run0 : Option (Grid 12) := box12133_9_gram227_run0Rows.map Grid.ofRows
private theorem box12133_9_gram227_run0_eq : (box12133_9_gram226_left.bind (run row12133Orientation.signs 5 0xb580b0844310b4984081)) = box12133_9_gram227_run0 := by decide +kernel

private theorem box12133_9_gram227_run : box12133_9_gram226_left.bind (run row12133Orientation.signs 5 0xb580b0844310b4984081) = box12133_9_gram227_run0 :=
  box12133_9_gram227_run0_eq

private def box12133_9_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram227_run0 0 0 1 10 (138420428953118) false).map Grid.toRows)
private def box12133_9_gram227_left : Option (Grid 12) := box12133_9_gram227_leftRows.map Grid.ofRows
private theorem box12133_9_gram227_left_eq : splitChild? row12133Orientation.signs box12133_9_gram227_run0 0 0 1 10 (138420428953118) false = box12133_9_gram227_left := by decide +kernel

private def box12133_9_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram227_run0 0 0 1 10 (138420428953118) true).map Grid.toRows)
private def box12133_9_gram227_right : Option (Grid 12) := box12133_9_gram227_rightRows.map Grid.ofRows
private theorem box12133_9_gram227_right_eq : splitChild? row12133Orientation.signs box12133_9_gram227_run0 0 0 1 10 (138420428953118) true = box12133_9_gram227_right := by decide +kernel

private def box12133_9_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram227_left.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_9_gram228_run0 : Option (Grid 12) := box12133_9_gram228_run0Rows.map Grid.ofRows
private theorem box12133_9_gram228_run0_eq : (box12133_9_gram227_left.bind (run row12133Orientation.signs 1 0xa041)) = box12133_9_gram228_run0 := by decide +kernel

private theorem box12133_9_gram228_run : box12133_9_gram227_left.bind (run row12133Orientation.signs 1 0xa041) = box12133_9_gram228_run0 :=
  box12133_9_gram228_run0_eq

private def box12133_9_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram228_run0 0 0 1 8 (50063314234064) false).map Grid.toRows)
private def box12133_9_gram228_left : Option (Grid 12) := box12133_9_gram228_leftRows.map Grid.ofRows
private theorem box12133_9_gram228_left_eq : splitChild? row12133Orientation.signs box12133_9_gram228_run0 0 0 1 8 (50063314234064) false = box12133_9_gram228_left := by decide +kernel

private def box12133_9_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram228_run0 0 0 1 8 (50063314234064) true).map Grid.toRows)
private def box12133_9_gram228_right : Option (Grid 12) := box12133_9_gram228_rightRows.map Grid.ofRows
private theorem box12133_9_gram228_right_eq : splitChild? row12133Orientation.signs box12133_9_gram228_run0 0 0 1 8 (50063314234064) true = box12133_9_gram228_right := by decide +kernel

private def box12133_9_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram228_left.bind (run row12133Orientation.signs 19 0x40b3b0624081b271213032106084843121a043106487b783b183a08140818671a84180418731))).map Grid.toRows)
private def box12133_9_gram229_run0 : Option (Grid 12) := box12133_9_gram229_run0Rows.map Grid.ofRows
private theorem box12133_9_gram229_run0_eq : (box12133_9_gram228_left.bind (run row12133Orientation.signs 19 0x40b3b0624081b271213032106084843121a043106487b783b183a08140818671a84180418731)) = box12133_9_gram229_run0 := by decide +kernel

private theorem box12133_9_gram229_run : box12133_9_gram228_left.bind (run row12133Orientation.signs 19 0x40b3b0624081b271213032106084843121a043106487b783b183a08140818671a84180418731) = box12133_9_gram229_run0 :=
  box12133_9_gram229_run0_eq

def box12133_9_gram229 : Tree 12 := .close 19 0x40b3b0624081b271213032106084843121a043106487b783b183a08140818671a84180418731
private theorem box12133_9_gram229_checked : box12133_9_gram229.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram228_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram229_run (by decide +kernel)

private def box12133_9_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram228_right.bind (run row12133Orientation.signs 32 0x92b8a29582956084b06292a18671b2a0ba403240642061204210a2956183b06292a192b863a7a29582956084b2a192a1ba402130642092b8a6b7a285b062b2a1ba40324042108295b062b2a192a1ba402130a28592a46084b062b2a18671ba40824032406420612042106084b062b27121306420ba85a2856084b2438671b58082403240642050a942a0a940a840ba81b781a341a041904143104210b19882a59184b084908443814081a84187318031))).map Grid.toRows)
private def box12133_9_gram230_run0 : Option (Grid 12) := box12133_9_gram230_run0Rows.map Grid.ofRows
private theorem box12133_9_gram230_run0_eq : (box12133_9_gram228_right.bind (run row12133Orientation.signs 32 0x92b8a29582956084b06292a18671b2a0ba403240642061204210a2956183b06292a192b863a7a29582956084b2a192a1ba402130642092b8a6b7a285b062b2a1ba40324042108295b062b2a192a1ba402130a28592a46084b062b2a18671ba40824032406420612042106084b062b27121306420ba85a2856084b2438671b58082403240642050a942a0a940a840ba81b781a341a041904143104210b19882a59184b084908443814081a84187318031)) = box12133_9_gram230_run0 := by decide +kernel

private def box12133_9_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram230_run0.bind (run row12133Orientation.signs 32 0x92b8a29582956084b06292a18671b2a0ba403240642061204210a2956183b06292a192b863a7a29582956084b2a192a1ba402130642092b8a6b7a285b062b2a1ba40324042108295b062b2a192a1ba402130a28592a46084b062b2a18671ba40824032406420612042106084b062b271))).map Grid.toRows)
private def box12133_9_gram230_run32 : Option (Grid 12) := box12133_9_gram230_run32Rows.map Grid.ofRows
private theorem box12133_9_gram230_run32_eq : (box12133_9_gram230_run0.bind (run row12133Orientation.signs 32 0x92b8a29582956084b06292a18671b2a0ba403240642061204210a2956183b06292a192b863a7a29582956084b2a192a1ba402130642092b8a6b7a285b062b2a1ba40324042108295b062b2a192a1ba402130a28592a46084b062b2a18671ba40824032406420612042106084b062b271)) = box12133_9_gram230_run32 := by decide +kernel

private def box12133_9_gram230_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram230_run32.bind (run row12133Orientation.signs 24 0x92b8a29582956084b06292a18671b2a0ba403240642061204210a2956183b06292a192b863a7a29582956084b2a192a1))).map Grid.toRows)
private def box12133_9_gram230_run64 : Option (Grid 12) := box12133_9_gram230_run64Rows.map Grid.ofRows
private theorem box12133_9_gram230_run64_eq : (box12133_9_gram230_run32.bind (run row12133Orientation.signs 24 0x92b8a29582956084b06292a18671b2a0ba403240642061204210a2956183b06292a192b863a7a29582956084b2a192a1)) = box12133_9_gram230_run64 := by decide +kernel

private theorem box12133_9_gram230_run : box12133_9_gram228_right.bind (run row12133Orientation.signs 88 0x92b8a29582956084b06292a18671b2a0ba403240642061204210a2956183b06292a192b863a7a29582956084b2a192a1ba402130642092b8a6b7a285b062b2a1ba40324042108295b062b2a192a1ba402130a28592a46084b062b2a18671ba40824032406420612042106084b062b27121306420ba85a2856084b2438671b58082403240642050a942a0a940a840ba81b781a341a041904143104210b19882a59184b084908443814081a84187318031) = box12133_9_gram230_run64 :=
  run_from_eq row12133Orientation.signs 32 56 0x92b8a29582956084b06292a18671b2a0ba403240642061204210a2956183b06292a192b863a7a29582956084b2a192a1ba402130642092b8a6b7a285b062b2a1ba40324042108295b062b2a192a1ba402130a28592a46084b062b2a18671ba40824032406420612042106084b062b27121306420ba85a2856084b2438671b58082403240642050a942a0a940a840ba81b781a341a041904143104210b19882a59184b084908443814081a84187318031 box12133_9_gram230_run0_eq (run_from_eq row12133Orientation.signs 32 24 0x92b8a29582956084b06292a18671b2a0ba403240642061204210a2956183b06292a192b863a7a29582956084b2a192a1ba402130642092b8a6b7a285b062b2a1ba40324042108295b062b2a192a1ba402130a28592a46084b062b2a18671ba40824032406420612042106084b062b271 box12133_9_gram230_run32_eq (box12133_9_gram230_run64_eq))

private def box12133_9_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram230_run64 0 0 4 8 (42471301154685) false).map Grid.toRows)
private def box12133_9_gram230_left : Option (Grid 12) := box12133_9_gram230_leftRows.map Grid.ofRows
private theorem box12133_9_gram230_left_eq : splitChild? row12133Orientation.signs box12133_9_gram230_run64 0 0 4 8 (42471301154685) false = box12133_9_gram230_left := by decide +kernel

private def box12133_9_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram230_run64 0 0 4 8 (42471301154685) true).map Grid.toRows)
private def box12133_9_gram230_right : Option (Grid 12) := box12133_9_gram230_rightRows.map Grid.ofRows
private theorem box12133_9_gram230_right_eq : splitChild? row12133Orientation.signs box12133_9_gram230_run64 0 0 4 8 (42471301154685) true = box12133_9_gram230_right := by decide +kernel

private def box12133_9_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram230_left.bind (run row12133Orientation.signs 12 0xba32ba21ba402130321021bab498b198a2859184a841ba40))).map Grid.toRows)
private def box12133_9_gram231_run0 : Option (Grid 12) := box12133_9_gram231_run0Rows.map Grid.ofRows
private theorem box12133_9_gram231_run0_eq : (box12133_9_gram230_left.bind (run row12133Orientation.signs 12 0xba32ba21ba402130321021bab498b198a2859184a841ba40)) = box12133_9_gram231_run0 := by decide +kernel

private theorem box12133_9_gram231_run : box12133_9_gram230_left.bind (run row12133Orientation.signs 12 0xba32ba21ba402130321021bab498b198a2859184a841ba40) = box12133_9_gram231_run0 :=
  box12133_9_gram231_run0_eq

def box12133_9_gram231 : Tree 12 := .close 12 0xba32ba21ba402130321021bab498b198a2859184a841ba40
private theorem box12133_9_gram231_checked : box12133_9_gram231.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram230_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram231_run (by decide +kernel)

private def box12133_9_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram230_right.bind (run row12133Orientation.signs 18 0xb21021ba21a9b198a295ba859184b0848043b06292a143814081a841b2a0ba40a8402130))).map Grid.toRows)
private def box12133_9_gram232_run0 : Option (Grid 12) := box12133_9_gram232_run0Rows.map Grid.ofRows
private theorem box12133_9_gram232_run0_eq : (box12133_9_gram230_right.bind (run row12133Orientation.signs 18 0xb21021ba21a9b198a295ba859184b0848043b06292a143814081a841b2a0ba40a8402130)) = box12133_9_gram232_run0 := by decide +kernel

private theorem box12133_9_gram232_run : box12133_9_gram230_right.bind (run row12133Orientation.signs 18 0xb21021ba21a9b198a295ba859184b0848043b06292a143814081a841b2a0ba40a8402130) = box12133_9_gram232_run0 :=
  box12133_9_gram232_run0_eq

def box12133_9_gram232 : Tree 12 := .close 18 0xb21021ba21a9b198a295ba859184b0848043b06292a143814081a841b2a0ba40a8402130
private theorem box12133_9_gram232_checked : box12133_9_gram232.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram230_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram232_run (by decide +kernel)

def box12133_9_gram230 : Tree 12 := .split 88 0x92b8a29582956084b06292a18671b2a0ba403240642061204210a2956183b06292a192b863a7a29582956084b2a192a1ba402130642092b8a6b7a285b062b2a1ba40324042108295b062b2a192a1ba402130a28592a46084b062b2a18671ba40824032406420612042106084b062b27121306420ba85a2856084b2438671b58082403240642050a942a0a940a840ba81b781a341a041904143104210b19882a59184b084908443814081a84187318031 4 8 (42471301154685) box12133_9_gram231 box12133_9_gram232
private theorem box12133_9_gram230_checked : box12133_9_gram230.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram228_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram230_run box12133_9_gram230_left_eq box12133_9_gram230_right_eq box12133_9_gram231_checked box12133_9_gram232_checked

def box12133_9_gram228 : Tree 12 := .split 1 0xa041 1 8 (50063314234064) box12133_9_gram229 box12133_9_gram230
private theorem box12133_9_gram228_checked : box12133_9_gram228.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram227_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram228_run box12133_9_gram228_left_eq box12133_9_gram228_right_eq box12133_9_gram229_checked box12133_9_gram230_checked

private def box12133_9_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram227_right.bind (run row12133Orientation.signs 4 0xb19891a4a341a041))).map Grid.toRows)
private def box12133_9_gram233_run0 : Option (Grid 12) := box12133_9_gram233_run0Rows.map Grid.ofRows
private theorem box12133_9_gram233_run0_eq : (box12133_9_gram227_right.bind (run row12133Orientation.signs 4 0xb19891a4a341a041)) = box12133_9_gram233_run0 := by decide +kernel

private theorem box12133_9_gram233_run : box12133_9_gram227_right.bind (run row12133Orientation.signs 4 0xb19891a4a341a041) = box12133_9_gram233_run0 :=
  box12133_9_gram233_run0_eq

private def box12133_9_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram233_run0 0 0 1 8 (50063314234064) false).map Grid.toRows)
private def box12133_9_gram233_left : Option (Grid 12) := box12133_9_gram233_leftRows.map Grid.ofRows
private theorem box12133_9_gram233_left_eq : splitChild? row12133Orientation.signs box12133_9_gram233_run0 0 0 1 8 (50063314234064) false = box12133_9_gram233_left := by decide +kernel

private def box12133_9_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram233_run0 0 0 1 8 (50063314234064) true).map Grid.toRows)
private def box12133_9_gram233_right : Option (Grid 12) := box12133_9_gram233_rightRows.map Grid.ofRows
private theorem box12133_9_gram233_right_eq : splitChild? row12133Orientation.signs box12133_9_gram233_run0 0 0 1 8 (50063314234064) true = box12133_9_gram233_right := by decide +kernel

private def box12133_9_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram233_left.bind (run row12133Orientation.signs 32 0xba2121b0b2a0b1a021a0a290ba40a940213032ba90bab49892b6a095ba85a28592a4b584b084b5a354a3b062b2a19681a841a34190418431b4a054a06180ba40a940a84082404310421096b854b853a8b4985098b076ba85a285618490846084b5a342a3a081708140818671a841a341904184316480ba40a840431053a86487b076ba8571b37483b1836183a043ba81b7814381708140818671a84180418731))).map Grid.toRows)
private def box12133_9_gram234_run0 : Option (Grid 12) := box12133_9_gram234_run0Rows.map Grid.ofRows
private theorem box12133_9_gram234_run0_eq : (box12133_9_gram233_left.bind (run row12133Orientation.signs 32 0xba2121b0b2a0b1a021a0a290ba40a940213032ba90bab49892b6a095ba85a28592a4b584b084b5a354a3b062b2a19681a841a34190418431b4a054a06180ba40a940a84082404310421096b854b853a8b4985098b076ba85a285618490846084b5a342a3a081708140818671a841a341904184316480ba40a840431053a86487b076ba8571b37483b1836183a043ba81b7814381708140818671a84180418731)) = box12133_9_gram234_run0 := by decide +kernel

private def box12133_9_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram234_run0.bind (run row12133Orientation.signs 32 0xba2121b0b2a0b1a021a0a290ba40a940213032ba90bab49892b6a095ba85a28592a4b584b084b5a354a3b062b2a19681a841a34190418431b4a054a06180ba40a940a84082404310421096b854b853a8b4985098b076ba85a285618490846084))).map Grid.toRows)
private def box12133_9_gram234_run32 : Option (Grid 12) := box12133_9_gram234_run32Rows.map Grid.ofRows
private theorem box12133_9_gram234_run32_eq : (box12133_9_gram234_run0.bind (run row12133Orientation.signs 32 0xba2121b0b2a0b1a021a0a290ba40a940213032ba90bab49892b6a095ba85a28592a4b584b084b5a354a3b062b2a19681a841a34190418431b4a054a06180ba40a940a84082404310421096b854b853a8b4985098b076ba85a285618490846084)) = box12133_9_gram234_run32 := by decide +kernel

private def box12133_9_gram234_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram234_run32.bind (run row12133Orientation.signs 16 0xba2121b0b2a0b1a021a0a290ba40a940213032ba90bab49892b6a095ba85a285))).map Grid.toRows)
private def box12133_9_gram234_run64 : Option (Grid 12) := box12133_9_gram234_run64Rows.map Grid.ofRows
private theorem box12133_9_gram234_run64_eq : (box12133_9_gram234_run32.bind (run row12133Orientation.signs 16 0xba2121b0b2a0b1a021a0a290ba40a940213032ba90bab49892b6a095ba85a285)) = box12133_9_gram234_run64 := by decide +kernel

private theorem box12133_9_gram234_run : box12133_9_gram233_left.bind (run row12133Orientation.signs 80 0xba2121b0b2a0b1a021a0a290ba40a940213032ba90bab49892b6a095ba85a28592a4b584b084b5a354a3b062b2a19681a841a34190418431b4a054a06180ba40a940a84082404310421096b854b853a8b4985098b076ba85a285618490846084b5a342a3a081708140818671a841a341904184316480ba40a840431053a86487b076ba8571b37483b1836183a043ba81b7814381708140818671a84180418731) = box12133_9_gram234_run64 :=
  run_from_eq row12133Orientation.signs 32 48 0xba2121b0b2a0b1a021a0a290ba40a940213032ba90bab49892b6a095ba85a28592a4b584b084b5a354a3b062b2a19681a841a34190418431b4a054a06180ba40a940a84082404310421096b854b853a8b4985098b076ba85a285618490846084b5a342a3a081708140818671a841a341904184316480ba40a840431053a86487b076ba8571b37483b1836183a043ba81b7814381708140818671a84180418731 box12133_9_gram234_run0_eq (run_from_eq row12133Orientation.signs 32 16 0xba2121b0b2a0b1a021a0a290ba40a940213032ba90bab49892b6a095ba85a28592a4b584b084b5a354a3b062b2a19681a841a34190418431b4a054a06180ba40a940a84082404310421096b854b853a8b4985098b076ba85a285618490846084 box12133_9_gram234_run32_eq (box12133_9_gram234_run64_eq))

def box12133_9_gram234 : Tree 12 := .close 80 0xba2121b0b2a0b1a021a0a290ba40a940213032ba90bab49892b6a095ba85a28592a4b584b084b5a354a3b062b2a19681a841a34190418431b4a054a06180ba40a940a84082404310421096b854b853a8b4985098b076ba85a285618490846084b5a342a3a081708140818671a841a341904184316480ba40a840431053a86487b076ba8571b37483b1836183a043ba81b7814381708140818671a84180418731
private theorem box12133_9_gram234_checked : box12133_9_gram234.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram233_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram234_run (by decide +kernel)

private def box12133_9_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram233_right.bind (run row12133Orientation.signs 32 0xba2121b0b2a0b1a0ba90a25021303210b0a950a990b8ba85b052b2a1ba8121a0b580a250a94050a9b09890a5a095ba85a940a840a095908550a9a9405098a0419041908440818031))).map Grid.toRows)
private def box12133_9_gram235_run0 : Option (Grid 12) := box12133_9_gram235_run0Rows.map Grid.ofRows
private theorem box12133_9_gram235_run0_eq : (box12133_9_gram233_right.bind (run row12133Orientation.signs 32 0xba2121b0b2a0b1a0ba90a25021303210b0a950a990b8ba85b052b2a1ba8121a0b580a250a94050a9b09890a5a095ba85a940a840a095908550a9a9405098a0419041908440818031)) = box12133_9_gram235_run0 := by decide +kernel

private def box12133_9_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram235_run0.bind (run row12133Orientation.signs 4 0xba2121b0b2a0b1a0))).map Grid.toRows)
private def box12133_9_gram235_run32 : Option (Grid 12) := box12133_9_gram235_run32Rows.map Grid.ofRows
private theorem box12133_9_gram235_run32_eq : (box12133_9_gram235_run0.bind (run row12133Orientation.signs 4 0xba2121b0b2a0b1a0)) = box12133_9_gram235_run32 := by decide +kernel

private theorem box12133_9_gram235_run : box12133_9_gram233_right.bind (run row12133Orientation.signs 36 0xba2121b0b2a0b1a0ba90a25021303210b0a950a990b8ba85b052b2a1ba8121a0b580a250a94050a9b09890a5a095ba85a940a840a095908550a9a9405098a0419041908440818031) = box12133_9_gram235_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0xba2121b0b2a0b1a0ba90a25021303210b0a950a990b8ba85b052b2a1ba8121a0b580a250a94050a9b09890a5a095ba85a940a840a095908550a9a9405098a0419041908440818031 box12133_9_gram235_run0_eq (box12133_9_gram235_run32_eq)

def box12133_9_gram235 : Tree 12 := .close 36 0xba2121b0b2a0b1a0ba90a25021303210b0a950a990b8ba85b052b2a1ba8121a0b580a250a94050a9b09890a5a095ba85a940a840a095908550a9a9405098a0419041908440818031
private theorem box12133_9_gram235_checked : box12133_9_gram235.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram233_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram235_run (by decide +kernel)

def box12133_9_gram233 : Tree 12 := .split 4 0xb19891a4a341a041 1 8 (50063314234064) box12133_9_gram234 box12133_9_gram235
private theorem box12133_9_gram233_checked : box12133_9_gram233.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram227_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram233_run box12133_9_gram233_left_eq box12133_9_gram233_right_eq box12133_9_gram234_checked box12133_9_gram235_checked

def box12133_9_gram227 : Tree 12 := .split 5 0xb580b0844310b4984081 1 10 (138420428953118) box12133_9_gram228 box12133_9_gram233
private theorem box12133_9_gram227_checked : box12133_9_gram227.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram226_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram227_run box12133_9_gram227_left_eq box12133_9_gram227_right_eq box12133_9_gram228_checked box12133_9_gram233_checked

private def box12133_9_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram226_right.bind (run row12133Orientation.signs 29 0xb062b27121b0b076b08460848671b27170314031b280431064b7b08471b361b374b18041b7314031431064b9b498b19891847481438170814081))).map Grid.toRows)
private def box12133_9_gram236_run0 : Option (Grid 12) := box12133_9_gram236_run0Rows.map Grid.ofRows
private theorem box12133_9_gram236_run0_eq : (box12133_9_gram226_right.bind (run row12133Orientation.signs 29 0xb062b27121b0b076b08460848671b27170314031b280431064b7b08471b361b374b18041b7314031431064b9b498b19891847481438170814081)) = box12133_9_gram236_run0 := by decide +kernel

private theorem box12133_9_gram236_run : box12133_9_gram226_right.bind (run row12133Orientation.signs 29 0xb062b27121b0b076b08460848671b27170314031b280431064b7b08471b361b374b18041b7314031431064b9b498b19891847481438170814081) = box12133_9_gram236_run0 :=
  box12133_9_gram236_run0_eq

def box12133_9_gram236 : Tree 12 := .close 29 0xb062b27121b0b076b08460848671b27170314031b280431064b7b08471b361b374b18041b7314031431064b9b498b19891847481438170814081
private theorem box12133_9_gram236_checked : box12133_9_gram236.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram226_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram236_run (by decide +kernel)

def box12133_9_gram226 : Tree 12 := .split 4 0x96b8867161838731 4 8 (61625195447456) box12133_9_gram227 box12133_9_gram236
private theorem box12133_9_gram226_checked : box12133_9_gram226.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram225_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram226_run box12133_9_gram226_left_eq box12133_9_gram226_right_eq box12133_9_gram227_checked box12133_9_gram236_checked

private def box12133_9_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram225_right.bind (run row12133Orientation.signs 3 0x904140818031))).map Grid.toRows)
private def box12133_9_gram237_run0 : Option (Grid 12) := box12133_9_gram237_run0Rows.map Grid.ofRows
private theorem box12133_9_gram237_run0_eq : (box12133_9_gram225_right.bind (run row12133Orientation.signs 3 0x904140818031)) = box12133_9_gram237_run0 := by decide +kernel

private theorem box12133_9_gram237_run : box12133_9_gram225_right.bind (run row12133Orientation.signs 3 0x904140818031) = box12133_9_gram237_run0 :=
  box12133_9_gram237_run0_eq

private def box12133_9_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram237_run0 0 0 4 8 (61625195447456) false).map Grid.toRows)
private def box12133_9_gram237_left : Option (Grid 12) := box12133_9_gram237_leftRows.map Grid.ofRows
private theorem box12133_9_gram237_left_eq : splitChild? row12133Orientation.signs box12133_9_gram237_run0 0 0 4 8 (61625195447456) false = box12133_9_gram237_left := by decide +kernel

private def box12133_9_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram237_run0 0 0 4 8 (61625195447456) true).map Grid.toRows)
private def box12133_9_gram237_right : Option (Grid 12) := box12133_9_gram237_rightRows.map Grid.ofRows
private theorem box12133_9_gram237_right_eq : splitChild? row12133Orientation.signs box12133_9_gram237_run0 0 0 4 8 (61625195447456) true = box12133_9_gram237_right := by decide +kernel

private def box12133_9_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram237_left.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_9_gram238_run0 : Option (Grid 12) := box12133_9_gram238_run0Rows.map Grid.ofRows
private theorem box12133_9_gram238_run0_eq : (box12133_9_gram237_left.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_9_gram238_run0 := by decide +kernel

private theorem box12133_9_gram238_run : box12133_9_gram237_left.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_9_gram238_run0 :=
  box12133_9_gram238_run0_eq

private def box12133_9_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram238_run0 0 0 1 10 (138420428953118) false).map Grid.toRows)
private def box12133_9_gram238_left : Option (Grid 12) := box12133_9_gram238_leftRows.map Grid.ofRows
private theorem box12133_9_gram238_left_eq : splitChild? row12133Orientation.signs box12133_9_gram238_run0 0 0 1 10 (138420428953118) false = box12133_9_gram238_left := by decide +kernel

private def box12133_9_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram238_run0 0 0 1 10 (138420428953118) true).map Grid.toRows)
private def box12133_9_gram238_right : Option (Grid 12) := box12133_9_gram238_rightRows.map Grid.ofRows
private theorem box12133_9_gram238_right_eq : splitChild? row12133Orientation.signs box12133_9_gram238_run0 0 0 1 10 (138420428953118) true = box12133_9_gram238_right := by decide +kernel

private theorem box12133_9_gram239_run : box12133_9_gram238_left.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram238_left :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram238_left

private def box12133_9_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram238_left 0 0 1 8 (95040150798000) false).map Grid.toRows)
private def box12133_9_gram239_left : Option (Grid 12) := box12133_9_gram239_leftRows.map Grid.ofRows
private theorem box12133_9_gram239_left_eq : splitChild? row12133Orientation.signs box12133_9_gram238_left 0 0 1 8 (95040150798000) false = box12133_9_gram239_left := by decide +kernel

private def box12133_9_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram238_left 0 0 1 8 (95040150798000) true).map Grid.toRows)
private def box12133_9_gram239_right : Option (Grid 12) := box12133_9_gram239_rightRows.map Grid.ofRows
private theorem box12133_9_gram239_right_eq : splitChild? row12133Orientation.signs box12133_9_gram238_left 0 0 1 8 (95040150798000) true = box12133_9_gram239_right := by decide +kernel

private def box12133_9_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram239_left.bind (run row12133Orientation.signs 8 0xa041b5804210b198b084908140818031))).map Grid.toRows)
private def box12133_9_gram240_run0 : Option (Grid 12) := box12133_9_gram240_run0Rows.map Grid.ofRows
private theorem box12133_9_gram240_run0_eq : (box12133_9_gram239_left.bind (run row12133Orientation.signs 8 0xa041b5804210b198b084908140818031)) = box12133_9_gram240_run0 := by decide +kernel

private theorem box12133_9_gram240_run : box12133_9_gram239_left.bind (run row12133Orientation.signs 8 0xa041b5804210b198b084908140818031) = box12133_9_gram240_run0 :=
  box12133_9_gram240_run0_eq

private def box12133_9_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram240_run0 0 0 4 8 (42471301154685) false).map Grid.toRows)
private def box12133_9_gram240_left : Option (Grid 12) := box12133_9_gram240_leftRows.map Grid.ofRows
private theorem box12133_9_gram240_left_eq : splitChild? row12133Orientation.signs box12133_9_gram240_run0 0 0 4 8 (42471301154685) false = box12133_9_gram240_left := by decide +kernel

private def box12133_9_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram240_run0 0 0 4 8 (42471301154685) true).map Grid.toRows)
private def box12133_9_gram240_right : Option (Grid 12) := box12133_9_gram240_rightRows.map Grid.ofRows
private theorem box12133_9_gram240_right_eq : splitChild? row12133Orientation.signs box12133_9_gram240_run0 0 0 4 8 (42471301154685) true = box12133_9_gram240_right := by decide +kernel

private def box12133_9_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram240_left.bind (run row12133Orientation.signs 32 0xb04343b2b062b4326032b2a142a12130321021ba42a5a285824054b842a5ba85b58050a954b8b084b580a94050a9b498b198b098a98491849084ba814381a841a840))).map Grid.toRows)
private def box12133_9_gram241_run0 : Option (Grid 12) := box12133_9_gram241_run0Rows.map Grid.ofRows
private theorem box12133_9_gram241_run0_eq : (box12133_9_gram240_left.bind (run row12133Orientation.signs 32 0xb04343b2b062b4326032b2a142a12130321021ba42a5a285824054b842a5ba85b58050a954b8b084b580a94050a9b498b198b098a98491849084ba814381a841a840)) = box12133_9_gram241_run0 := by decide +kernel

private def box12133_9_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram241_run0.bind (run row12133Orientation.signs 1 0xb043))).map Grid.toRows)
private def box12133_9_gram241_run32 : Option (Grid 12) := box12133_9_gram241_run32Rows.map Grid.ofRows
private theorem box12133_9_gram241_run32_eq : (box12133_9_gram241_run0.bind (run row12133Orientation.signs 1 0xb043)) = box12133_9_gram241_run32 := by decide +kernel

private theorem box12133_9_gram241_run : box12133_9_gram240_left.bind (run row12133Orientation.signs 33 0xb04343b2b062b4326032b2a142a12130321021ba42a5a285824054b842a5ba85b58050a954b8b084b580a94050a9b498b198b098a98491849084ba814381a841a840) = box12133_9_gram241_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xb04343b2b062b4326032b2a142a12130321021ba42a5a285824054b842a5ba85b58050a954b8b084b580a94050a9b498b198b098a98491849084ba814381a841a840 box12133_9_gram241_run0_eq (box12133_9_gram241_run32_eq)

def box12133_9_gram241 : Tree 12 := .close 33 0xb04343b2b062b4326032b2a142a12130321021ba42a5a285824054b842a5ba85b58050a954b8b084b580a94050a9b498b198b098a98491849084ba814381a841a840
private theorem box12133_9_gram241_checked : box12133_9_gram241.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram240_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram241_run (by decide +kernel)

private def box12133_9_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram240_right.bind (run row12133Orientation.signs 26 0xba21a2502150ba402130321050a921a590a5a095ba85a085b1a451a45490b580a940a840b498b0985098ba8590844081a841a840))).map Grid.toRows)
private def box12133_9_gram242_run0 : Option (Grid 12) := box12133_9_gram242_run0Rows.map Grid.ofRows
private theorem box12133_9_gram242_run0_eq : (box12133_9_gram240_right.bind (run row12133Orientation.signs 26 0xba21a2502150ba402130321050a921a590a5a095ba85a085b1a451a45490b580a940a840b498b0985098ba8590844081a841a840)) = box12133_9_gram242_run0 := by decide +kernel

private theorem box12133_9_gram242_run : box12133_9_gram240_right.bind (run row12133Orientation.signs 26 0xba21a2502150ba402130321050a921a590a5a095ba85a085b1a451a45490b580a940a840b498b0985098ba8590844081a841a840) = box12133_9_gram242_run0 :=
  box12133_9_gram242_run0_eq

def box12133_9_gram242 : Tree 12 := .close 26 0xba21a2502150ba402130321050a921a590a5a095ba85a085b1a451a45490b580a940a840b498b0985098ba8590844081a841a840
private theorem box12133_9_gram242_checked : box12133_9_gram242.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram240_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram242_run (by decide +kernel)

def box12133_9_gram240 : Tree 12 := .split 8 0xa041b5804210b198b084908140818031 4 8 (42471301154685) box12133_9_gram241 box12133_9_gram242
private theorem box12133_9_gram240_checked : box12133_9_gram240.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram239_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram240_run box12133_9_gram240_left_eq box12133_9_gram240_right_eq box12133_9_gram241_checked box12133_9_gram242_checked

private def box12133_9_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram239_right.bind (run row12133Orientation.signs 6 0xb580b198b098908490818031))).map Grid.toRows)
private def box12133_9_gram243_run0 : Option (Grid 12) := box12133_9_gram243_run0Rows.map Grid.ofRows
private theorem box12133_9_gram243_run0_eq : (box12133_9_gram239_right.bind (run row12133Orientation.signs 6 0xb580b198b098908490818031)) = box12133_9_gram243_run0 := by decide +kernel

private theorem box12133_9_gram243_run : box12133_9_gram239_right.bind (run row12133Orientation.signs 6 0xb580b198b098908490818031) = box12133_9_gram243_run0 :=
  box12133_9_gram243_run0_eq

private def box12133_9_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram243_run0 0 0 4 8 (42471301154685) false).map Grid.toRows)
private def box12133_9_gram243_left : Option (Grid 12) := box12133_9_gram243_leftRows.map Grid.ofRows
private theorem box12133_9_gram243_left_eq : splitChild? row12133Orientation.signs box12133_9_gram243_run0 0 0 4 8 (42471301154685) false = box12133_9_gram243_left := by decide +kernel

private def box12133_9_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram243_run0 0 0 4 8 (42471301154685) true).map Grid.toRows)
private def box12133_9_gram243_right : Option (Grid 12) := box12133_9_gram243_rightRows.map Grid.ofRows
private theorem box12133_9_gram243_right_eq : splitChild? row12133Orientation.signs box12133_9_gram243_run0 0 0 4 8 (42471301154685) true = box12133_9_gram243_right := by decide +kernel

private def box12133_9_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram243_left.bind (run row12133Orientation.signs 22 0xb052b2a1ba81b5815081a25151b8b19881a5ba8551a454b8b58151a951a4a94154b8b498b09891849084a841))).map Grid.toRows)
private def box12133_9_gram244_run0 : Option (Grid 12) := box12133_9_gram244_run0Rows.map Grid.ofRows
private theorem box12133_9_gram244_run0_eq : (box12133_9_gram243_left.bind (run row12133Orientation.signs 22 0xb052b2a1ba81b5815081a25151b8b19881a5ba8551a454b8b58151a951a4a94154b8b498b09891849084a841)) = box12133_9_gram244_run0 := by decide +kernel

private theorem box12133_9_gram244_run : box12133_9_gram243_left.bind (run row12133Orientation.signs 22 0xb052b2a1ba81b5815081a25151b8b19881a5ba8551a454b8b58151a951a4a94154b8b498b09891849084a841) = box12133_9_gram244_run0 :=
  box12133_9_gram244_run0_eq

def box12133_9_gram244 : Tree 12 := .close 22 0xb052b2a1ba81b5815081a25151b8b19881a5ba8551a454b8b58151a951a4a94154b8b498b09891849084a841
private theorem box12133_9_gram244_checked : box12133_9_gram244.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram243_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram244_run (by decide +kernel)

private def box12133_9_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram243_right.bind (run row12133Orientation.signs 32 0xba32a2b1b2a1ba2132a021a0a2503240a31050a9b19842a5a0959185a3b4a0b4b1a451a4b084ba41a941a041421054b851b8b498b1985098ba8591849084ba8143814081a841))).map Grid.toRows)
private def box12133_9_gram245_run0 : Option (Grid 12) := box12133_9_gram245_run0Rows.map Grid.ofRows
private theorem box12133_9_gram245_run0_eq : (box12133_9_gram243_right.bind (run row12133Orientation.signs 32 0xba32a2b1b2a1ba2132a021a0a2503240a31050a9b19842a5a0959185a3b4a0b4b1a451a4b084ba41a941a041421054b851b8b498b1985098ba8591849084ba8143814081a841)) = box12133_9_gram245_run0 := by decide +kernel

private def box12133_9_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram245_run0.bind (run row12133Orientation.signs 3 0xba32a2b1b2a1))).map Grid.toRows)
private def box12133_9_gram245_run32 : Option (Grid 12) := box12133_9_gram245_run32Rows.map Grid.ofRows
private theorem box12133_9_gram245_run32_eq : (box12133_9_gram245_run0.bind (run row12133Orientation.signs 3 0xba32a2b1b2a1)) = box12133_9_gram245_run32 := by decide +kernel

private theorem box12133_9_gram245_run : box12133_9_gram243_right.bind (run row12133Orientation.signs 35 0xba32a2b1b2a1ba2132a021a0a2503240a31050a9b19842a5a0959185a3b4a0b4b1a451a4b084ba41a941a041421054b851b8b498b1985098ba8591849084ba8143814081a841) = box12133_9_gram245_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xba32a2b1b2a1ba2132a021a0a2503240a31050a9b19842a5a0959185a3b4a0b4b1a451a4b084ba41a941a041421054b851b8b498b1985098ba8591849084ba8143814081a841 box12133_9_gram245_run0_eq (box12133_9_gram245_run32_eq)

def box12133_9_gram245 : Tree 12 := .close 35 0xba32a2b1b2a1ba2132a021a0a2503240a31050a9b19842a5a0959185a3b4a0b4b1a451a4b084ba41a941a041421054b851b8b498b1985098ba8591849084ba8143814081a841
private theorem box12133_9_gram245_checked : box12133_9_gram245.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram243_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram245_run (by decide +kernel)

def box12133_9_gram243 : Tree 12 := .split 6 0xb580b198b098908490818031 4 8 (42471301154685) box12133_9_gram244 box12133_9_gram245
private theorem box12133_9_gram243_checked : box12133_9_gram243.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram239_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram243_run box12133_9_gram243_left_eq box12133_9_gram243_right_eq box12133_9_gram244_checked box12133_9_gram245_checked

def box12133_9_gram239 : Tree 12 := .split 0 0x0 1 8 (95040150798000) box12133_9_gram240 box12133_9_gram243
private theorem box12133_9_gram239_checked : box12133_9_gram239.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram238_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram239_run box12133_9_gram239_left_eq box12133_9_gram239_right_eq box12133_9_gram240_checked box12133_9_gram243_checked

private def box12133_9_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram238_right.bind (run row12133Orientation.signs 2 0xa94191a4))).map Grid.toRows)
private def box12133_9_gram246_run0 : Option (Grid 12) := box12133_9_gram246_run0Rows.map Grid.ofRows
private theorem box12133_9_gram246_run0_eq : (box12133_9_gram238_right.bind (run row12133Orientation.signs 2 0xa94191a4)) = box12133_9_gram246_run0 := by decide +kernel

private theorem box12133_9_gram246_run : box12133_9_gram238_right.bind (run row12133Orientation.signs 2 0xa94191a4) = box12133_9_gram246_run0 :=
  box12133_9_gram246_run0_eq

private def box12133_9_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram246_run0 0 0 1 8 (95040150798000) false).map Grid.toRows)
private def box12133_9_gram246_left : Option (Grid 12) := box12133_9_gram246_leftRows.map Grid.ofRows
private theorem box12133_9_gram246_left_eq : splitChild? row12133Orientation.signs box12133_9_gram246_run0 0 0 1 8 (95040150798000) false = box12133_9_gram246_left := by decide +kernel

private def box12133_9_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram246_run0 0 0 1 8 (95040150798000) true).map Grid.toRows)
private def box12133_9_gram246_right : Option (Grid 12) := box12133_9_gram246_rightRows.map Grid.ofRows
private theorem box12133_9_gram246_right_eq : splitChild? row12133Orientation.signs box12133_9_gram246_run0 0 0 1 8 (95040150798000) true = box12133_9_gram246_right := by decide +kernel

private def box12133_9_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram246_left.bind (run row12133Orientation.signs 32 0x108551a4549090bab052b2a1b5812130ba85a28551a4324042a550a4b5815490a84051a450a4ba81a04154904210b198b09850989084438190814081a8418031))).map Grid.toRows)
private def box12133_9_gram247_run0 : Option (Grid 12) := box12133_9_gram247_run0Rows.map Grid.ofRows
private theorem box12133_9_gram247_run0_eq : (box12133_9_gram246_left.bind (run row12133Orientation.signs 32 0x108551a4549090bab052b2a1b5812130ba85a28551a4324042a550a4b5815490a84051a450a4ba81a04154904210b198b09850989084438190814081a8418031)) = box12133_9_gram247_run0 := by decide +kernel

private theorem box12133_9_gram247_run : box12133_9_gram246_left.bind (run row12133Orientation.signs 32 0x108551a4549090bab052b2a1b5812130ba85a28551a4324042a550a4b5815490a84051a450a4ba81a04154904210b198b09850989084438190814081a8418031) = box12133_9_gram247_run0 :=
  box12133_9_gram247_run0_eq

def box12133_9_gram247 : Tree 12 := .close 32 0x108551a4549090bab052b2a1b5812130ba85a28551a4324042a550a4b5815490a84051a450a4ba81a04154904210b198b09850989084438190814081a8418031
private theorem box12133_9_gram247_checked : box12133_9_gram247.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram246_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram247_run (by decide +kernel)

private def box12133_9_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram246_right.bind (run row12133Orientation.signs 21 0xb052b2a1b5815081a251215051a9ba8551a4ba81a941b580548051b8b198b098509891849081a8418031))).map Grid.toRows)
private def box12133_9_gram248_run0 : Option (Grid 12) := box12133_9_gram248_run0Rows.map Grid.ofRows
private theorem box12133_9_gram248_run0_eq : (box12133_9_gram246_right.bind (run row12133Orientation.signs 21 0xb052b2a1b5815081a251215051a9ba8551a4ba81a941b580548051b8b198b098509891849081a8418031)) = box12133_9_gram248_run0 := by decide +kernel

private theorem box12133_9_gram248_run : box12133_9_gram246_right.bind (run row12133Orientation.signs 21 0xb052b2a1b5815081a251215051a9ba8551a4ba81a941b580548051b8b198b098509891849081a8418031) = box12133_9_gram248_run0 :=
  box12133_9_gram248_run0_eq

def box12133_9_gram248 : Tree 12 := .close 21 0xb052b2a1b5815081a251215051a9ba8551a4ba81a941b580548051b8b198b098509891849081a8418031
private theorem box12133_9_gram248_checked : box12133_9_gram248.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram246_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram248_run (by decide +kernel)

def box12133_9_gram246 : Tree 12 := .split 2 0xa94191a4 1 8 (95040150798000) box12133_9_gram247 box12133_9_gram248
private theorem box12133_9_gram246_checked : box12133_9_gram246.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram238_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram246_run box12133_9_gram246_left_eq box12133_9_gram246_right_eq box12133_9_gram247_checked box12133_9_gram248_checked

def box12133_9_gram238 : Tree 12 := .split 2 0xb4989184 1 10 (138420428953118) box12133_9_gram239 box12133_9_gram246
private theorem box12133_9_gram238_checked : box12133_9_gram238.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram237_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram238_run box12133_9_gram238_left_eq box12133_9_gram238_right_eq box12133_9_gram239_checked box12133_9_gram246_checked

private def box12133_9_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram237_right.bind (run row12133Orientation.signs 13 0x54b85198ba85b580a840b084a0419041b498b19891844081a841))).map Grid.toRows)
private def box12133_9_gram249_run0 : Option (Grid 12) := box12133_9_gram249_run0Rows.map Grid.ofRows
private theorem box12133_9_gram249_run0_eq : (box12133_9_gram237_right.bind (run row12133Orientation.signs 13 0x54b85198ba85b580a840b084a0419041b498b19891844081a841)) = box12133_9_gram249_run0 := by decide +kernel

private theorem box12133_9_gram249_run : box12133_9_gram237_right.bind (run row12133Orientation.signs 13 0x54b85198ba85b580a840b084a0419041b498b19891844081a841) = box12133_9_gram249_run0 :=
  box12133_9_gram249_run0_eq

private def box12133_9_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram249_run0 0 0 1 10 (138420428953118) false).map Grid.toRows)
private def box12133_9_gram249_left : Option (Grid 12) := box12133_9_gram249_leftRows.map Grid.ofRows
private theorem box12133_9_gram249_left_eq : splitChild? row12133Orientation.signs box12133_9_gram249_run0 0 0 1 10 (138420428953118) false = box12133_9_gram249_left := by decide +kernel

private def box12133_9_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram249_run0 0 0 1 10 (138420428953118) true).map Grid.toRows)
private def box12133_9_gram249_right : Option (Grid 12) := box12133_9_gram249_rightRows.map Grid.ofRows
private theorem box12133_9_gram249_right_eq : splitChild? row12133Orientation.signs box12133_9_gram249_run0 0 0 1 10 (138420428953118) true = box12133_9_gram249_right := by decide +kernel

private def box12133_9_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram249_left.bind (run row12133Orientation.signs 7 0xba41b1a4ba85a840ba84a841a041))).map Grid.toRows)
private def box12133_9_gram250_run0 : Option (Grid 12) := box12133_9_gram250_run0Rows.map Grid.ofRows
private theorem box12133_9_gram250_run0_eq : (box12133_9_gram249_left.bind (run row12133Orientation.signs 7 0xba41b1a4ba85a840ba84a841a041)) = box12133_9_gram250_run0 := by decide +kernel

private theorem box12133_9_gram250_run : box12133_9_gram249_left.bind (run row12133Orientation.signs 7 0xba41b1a4ba85a840ba84a841a041) = box12133_9_gram250_run0 :=
  box12133_9_gram250_run0_eq

private def box12133_9_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram250_run0 0 0 1 8 (95040150798000) false).map Grid.toRows)
private def box12133_9_gram250_left : Option (Grid 12) := box12133_9_gram250_leftRows.map Grid.ofRows
private theorem box12133_9_gram250_left_eq : splitChild? row12133Orientation.signs box12133_9_gram250_run0 0 0 1 8 (95040150798000) false = box12133_9_gram250_left := by decide +kernel

private def box12133_9_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram250_run0 0 0 1 8 (95040150798000) true).map Grid.toRows)
private def box12133_9_gram250_right : Option (Grid 12) := box12133_9_gram250_rightRows.map Grid.ofRows
private theorem box12133_9_gram250_right_eq : splitChild? row12133Orientation.signs box12133_9_gram250_run0 0 0 1 8 (95040150798000) true = box12133_9_gram250_right := by decide +kernel

private def box12133_9_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram250_left.bind (run row12133Orientation.signs 25 0x51a45194915454a051a09580518054b8b5985098a0b4905454a0b580958054805098ba85a0b4b0849084a0814081a8418031))).map Grid.toRows)
private def box12133_9_gram251_run0 : Option (Grid 12) := box12133_9_gram251_run0Rows.map Grid.ofRows
private theorem box12133_9_gram251_run0_eq : (box12133_9_gram250_left.bind (run row12133Orientation.signs 25 0x51a45194915454a051a09580518054b8b5985098a0b4905454a0b580958054805098ba85a0b4b0849084a0814081a8418031)) = box12133_9_gram251_run0 := by decide +kernel

private theorem box12133_9_gram251_run : box12133_9_gram250_left.bind (run row12133Orientation.signs 25 0x51a45194915454a051a09580518054b8b5985098a0b4905454a0b580958054805098ba85a0b4b0849084a0814081a8418031) = box12133_9_gram251_run0 :=
  box12133_9_gram251_run0_eq

def box12133_9_gram251 : Tree 12 := .close 25 0x51a45194915454a051a09580518054b8b5985098a0b4905454a0b580958054805098ba85a0b4b0849084a0814081a8418031
private theorem box12133_9_gram251_checked : box12133_9_gram251.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram250_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram251_run (by decide +kernel)

private def box12133_9_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram250_right.bind (run row12133Orientation.signs 18 0xb1989185b1a451a454b8b5985198ba85b5809580a850a8405098b08490844081a8418031))).map Grid.toRows)
private def box12133_9_gram252_run0 : Option (Grid 12) := box12133_9_gram252_run0Rows.map Grid.ofRows
private theorem box12133_9_gram252_run0_eq : (box12133_9_gram250_right.bind (run row12133Orientation.signs 18 0xb1989185b1a451a454b8b5985198ba85b5809580a850a8405098b08490844081a8418031)) = box12133_9_gram252_run0 := by decide +kernel

private theorem box12133_9_gram252_run : box12133_9_gram250_right.bind (run row12133Orientation.signs 18 0xb1989185b1a451a454b8b5985198ba85b5809580a850a8405098b08490844081a8418031) = box12133_9_gram252_run0 :=
  box12133_9_gram252_run0_eq

def box12133_9_gram252 : Tree 12 := .close 18 0xb1989185b1a451a454b8b5985198ba85b5809580a850a8405098b08490844081a8418031
private theorem box12133_9_gram252_checked : box12133_9_gram252.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram250_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram252_run (by decide +kernel)

def box12133_9_gram250 : Tree 12 := .split 7 0xba41b1a4ba85a840ba84a841a041 1 8 (95040150798000) box12133_9_gram251 box12133_9_gram252
private theorem box12133_9_gram250_checked : box12133_9_gram250.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram249_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram250_run box12133_9_gram250_left_eq box12133_9_gram250_right_eq box12133_9_gram251_checked box12133_9_gram252_checked

private def box12133_9_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram249_right.bind (run row12133Orientation.signs 32 0x321032ba21baa3b721b6b276ba8561b3a273a8b1a3b172b1b2a1b371a271ba41b731ba85b1a471b372b1b5a1ba41b731ba85b1a4b5a1ba41a840ba85b1a451a4ba81a841a041))).map Grid.toRows)
private def box12133_9_gram253_run0 : Option (Grid 12) := box12133_9_gram253_run0Rows.map Grid.ofRows
private theorem box12133_9_gram253_run0_eq : (box12133_9_gram249_right.bind (run row12133Orientation.signs 32 0x321032ba21baa3b721b6b276ba8561b3a273a8b1a3b172b1b2a1b371a271ba41b731ba85b1a471b372b1b5a1ba41b731ba85b1a4b5a1ba41a840ba85b1a451a4ba81a841a041)) = box12133_9_gram253_run0 := by decide +kernel

private def box12133_9_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram253_run0.bind (run row12133Orientation.signs 3 0x321032ba21ba))).map Grid.toRows)
private def box12133_9_gram253_run32 : Option (Grid 12) := box12133_9_gram253_run32Rows.map Grid.ofRows
private theorem box12133_9_gram253_run32_eq : (box12133_9_gram253_run0.bind (run row12133Orientation.signs 3 0x321032ba21ba)) = box12133_9_gram253_run32 := by decide +kernel

private theorem box12133_9_gram253_run : box12133_9_gram249_right.bind (run row12133Orientation.signs 35 0x321032ba21baa3b721b6b276ba8561b3a273a8b1a3b172b1b2a1b371a271ba41b731ba85b1a471b372b1b5a1ba41b731ba85b1a4b5a1ba41a840ba85b1a451a4ba81a841a041) = box12133_9_gram253_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0x321032ba21baa3b721b6b276ba8561b3a273a8b1a3b172b1b2a1b371a271ba41b731ba85b1a471b372b1b5a1ba41b731ba85b1a4b5a1ba41a840ba85b1a451a4ba81a841a041 box12133_9_gram253_run0_eq (box12133_9_gram253_run32_eq)

def box12133_9_gram253 : Tree 12 := .close 35 0x321032ba21baa3b721b6b276ba8561b3a273a8b1a3b172b1b2a1b371a271ba41b731ba85b1a471b372b1b5a1ba41b731ba85b1a4b5a1ba41a840ba85b1a451a4ba81a841a041
private theorem box12133_9_gram253_checked : box12133_9_gram253.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram249_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram253_run (by decide +kernel)

def box12133_9_gram249 : Tree 12 := .split 13 0x54b85198ba85b580a840b084a0419041b498b19891844081a841 1 10 (138420428953118) box12133_9_gram250 box12133_9_gram253
private theorem box12133_9_gram249_checked : box12133_9_gram249.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram237_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram249_run box12133_9_gram249_left_eq box12133_9_gram249_right_eq box12133_9_gram250_checked box12133_9_gram253_checked

def box12133_9_gram237 : Tree 12 := .split 3 0x904140818031 4 8 (61625195447456) box12133_9_gram238 box12133_9_gram249
private theorem box12133_9_gram237_checked : box12133_9_gram237.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram225_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram237_run box12133_9_gram237_left_eq box12133_9_gram237_right_eq box12133_9_gram238_checked box12133_9_gram249_checked

def box12133_9_gram225 : Tree 12 := .split 0 0x0 1 8 (72551732516032) box12133_9_gram226 box12133_9_gram237
private theorem box12133_9_gram225_checked : box12133_9_gram225.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram224_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram225_run box12133_9_gram225_left_eq box12133_9_gram225_right_eq box12133_9_gram226_checked box12133_9_gram237_checked

private def box12133_9_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram224_right.bind (run row12133Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box12133_9_gram254_run0 : Option (Grid 12) := box12133_9_gram254_run0Rows.map Grid.ofRows
private theorem box12133_9_gram254_run0_eq : (box12133_9_gram224_right.bind (run row12133Orientation.signs 2 0xa041a031)) = box12133_9_gram254_run0 := by decide +kernel

private theorem box12133_9_gram254_run : box12133_9_gram224_right.bind (run row12133Orientation.signs 2 0xa041a031) = box12133_9_gram254_run0 :=
  box12133_9_gram254_run0_eq

private def box12133_9_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram254_run0 0 0 1 8 (72551732516032) false).map Grid.toRows)
private def box12133_9_gram254_left : Option (Grid 12) := box12133_9_gram254_leftRows.map Grid.ofRows
private theorem box12133_9_gram254_left_eq : splitChild? row12133Orientation.signs box12133_9_gram254_run0 0 0 1 8 (72551732516032) false = box12133_9_gram254_left := by decide +kernel

private def box12133_9_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram254_run0 0 0 1 8 (72551732516032) true).map Grid.toRows)
private def box12133_9_gram254_right : Option (Grid 12) := box12133_9_gram254_rightRows.map Grid.ofRows
private theorem box12133_9_gram254_right_eq : splitChild? row12133Orientation.signs box12133_9_gram254_run0 0 0 1 8 (72551732516032) true = box12133_9_gram254_right := by decide +kernel

private def box12133_9_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram254_left.bind (run row12133Orientation.signs 8 0xa341431091a4438170814081a8318731))).map Grid.toRows)
private def box12133_9_gram255_run0 : Option (Grid 12) := box12133_9_gram255_run0Rows.map Grid.ofRows
private theorem box12133_9_gram255_run0_eq : (box12133_9_gram254_left.bind (run row12133Orientation.signs 8 0xa341431091a4438170814081a8318731)) = box12133_9_gram255_run0 := by decide +kernel

private theorem box12133_9_gram255_run : box12133_9_gram254_left.bind (run row12133Orientation.signs 8 0xa341431091a4438170814081a8318731) = box12133_9_gram255_run0 :=
  box12133_9_gram255_run0_eq

private def box12133_9_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram255_run0 0 0 4 8 (61625195447456) false).map Grid.toRows)
private def box12133_9_gram255_left : Option (Grid 12) := box12133_9_gram255_leftRows.map Grid.ofRows
private theorem box12133_9_gram255_left_eq : splitChild? row12133Orientation.signs box12133_9_gram255_run0 0 0 4 8 (61625195447456) false = box12133_9_gram255_left := by decide +kernel

private def box12133_9_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram255_run0 0 0 4 8 (61625195447456) true).map Grid.toRows)
private def box12133_9_gram255_right : Option (Grid 12) := box12133_9_gram255_rightRows.map Grid.ofRows
private theorem box12133_9_gram255_right_eq : splitChild? row12133Orientation.signs box12133_9_gram255_run0 0 0 4 8 (61625195447456) true = box12133_9_gram255_right := by decide +kernel

private def box12133_9_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram255_left.bind (run row12133Orientation.signs 32 0xa430a310431040a5a095908590a450a4a04340815490a950a94043105098908550a48073a0437081408190415490509891a450a48073a043a34190415490a9404310509891a490a470a4a9849084a04374814081a841))).map Grid.toRows)
private def box12133_9_gram256_run0 : Option (Grid 12) := box12133_9_gram256_run0Rows.map Grid.ofRows
private theorem box12133_9_gram256_run0_eq : (box12133_9_gram255_left.bind (run row12133Orientation.signs 32 0xa430a310431040a5a095908590a450a4a04340815490a950a94043105098908550a48073a0437081408190415490509891a450a48073a043a34190415490a9404310509891a490a470a4a9849084a04374814081a841)) = box12133_9_gram256_run0 := by decide +kernel

private def box12133_9_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram256_run0.bind (run row12133Orientation.signs 11 0xa430a310431040a5a095908590a450a4a04340815490))).map Grid.toRows)
private def box12133_9_gram256_run32 : Option (Grid 12) := box12133_9_gram256_run32Rows.map Grid.ofRows
private theorem box12133_9_gram256_run32_eq : (box12133_9_gram256_run0.bind (run row12133Orientation.signs 11 0xa430a310431040a5a095908590a450a4a04340815490)) = box12133_9_gram256_run32 := by decide +kernel

private theorem box12133_9_gram256_run : box12133_9_gram255_left.bind (run row12133Orientation.signs 43 0xa430a310431040a5a095908590a450a4a04340815490a950a94043105098908550a48073a0437081408190415490509891a450a48073a043a34190415490a9404310509891a490a470a4a9849084a04374814081a841) = box12133_9_gram256_run32 :=
  run_from_eq row12133Orientation.signs 32 11 0xa430a310431040a5a095908590a450a4a04340815490a950a94043105098908550a48073a0437081408190415490509891a450a48073a043a34190415490a9404310509891a490a470a4a9849084a04374814081a841 box12133_9_gram256_run0_eq (box12133_9_gram256_run32_eq)

def box12133_9_gram256 : Tree 12 := .close 43 0xa430a310431040a5a095908590a450a4a04340815490a950a94043105098908550a48073a0437081408190415490509891a450a48073a043a34190415490a9404310509891a490a470a4a9849084a04374814081a841
private theorem box12133_9_gram256_checked : box12133_9_gram256.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram255_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram256_run (by decide +kernel)

private def box12133_9_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram255_right.bind (run row12133Orientation.signs 24 0x40baba85a0b4b0a4b084b5a3ba73ba41a341ba314031a850a8405340b498b198509891849084a0434381408190418041))).map Grid.toRows)
private def box12133_9_gram257_run0 : Option (Grid 12) := box12133_9_gram257_run0Rows.map Grid.ofRows
private theorem box12133_9_gram257_run0_eq : (box12133_9_gram255_right.bind (run row12133Orientation.signs 24 0x40baba85a0b4b0a4b084b5a3ba73ba41a341ba314031a850a8405340b498b198509891849084a0434381408190418041)) = box12133_9_gram257_run0 := by decide +kernel

private theorem box12133_9_gram257_run : box12133_9_gram255_right.bind (run row12133Orientation.signs 24 0x40baba85a0b4b0a4b084b5a3ba73ba41a341ba314031a850a8405340b498b198509891849084a0434381408190418041) = box12133_9_gram257_run0 :=
  box12133_9_gram257_run0_eq

def box12133_9_gram257 : Tree 12 := .close 24 0x40baba85a0b4b0a4b084b5a3ba73ba41a341ba314031a850a8405340b498b198509891849084a0434381408190418041
private theorem box12133_9_gram257_checked : box12133_9_gram257.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram255_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram257_run (by decide +kernel)

def box12133_9_gram255 : Tree 12 := .split 8 0xa341431091a4438170814081a8318731 4 8 (61625195447456) box12133_9_gram256 box12133_9_gram257
private theorem box12133_9_gram255_checked : box12133_9_gram255.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram254_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram255_run box12133_9_gram255_left_eq box12133_9_gram255_right_eq box12133_9_gram256_checked box12133_9_gram257_checked

private def box12133_9_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram254_right.bind (run row12133Orientation.signs 4 0x904191a440818031))).map Grid.toRows)
private def box12133_9_gram258_run0 : Option (Grid 12) := box12133_9_gram258_run0Rows.map Grid.ofRows
private theorem box12133_9_gram258_run0_eq : (box12133_9_gram254_right.bind (run row12133Orientation.signs 4 0x904191a440818031)) = box12133_9_gram258_run0 := by decide +kernel

private theorem box12133_9_gram258_run : box12133_9_gram254_right.bind (run row12133Orientation.signs 4 0x904191a440818031) = box12133_9_gram258_run0 :=
  box12133_9_gram258_run0_eq

private def box12133_9_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram258_run0 0 0 4 8 (61625195447456) false).map Grid.toRows)
private def box12133_9_gram258_left : Option (Grid 12) := box12133_9_gram258_leftRows.map Grid.ofRows
private theorem box12133_9_gram258_left_eq : splitChild? row12133Orientation.signs box12133_9_gram258_run0 0 0 4 8 (61625195447456) false = box12133_9_gram258_left := by decide +kernel

private def box12133_9_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram258_run0 0 0 4 8 (61625195447456) true).map Grid.toRows)
private def box12133_9_gram258_right : Option (Grid 12) := box12133_9_gram258_rightRows.map Grid.ofRows
private theorem box12133_9_gram258_right_eq : splitChild? row12133Orientation.signs box12133_9_gram258_run0 0 0 4 8 (61625195447456) true = box12133_9_gram258_right := by decide +kernel

private def box12133_9_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram258_left.bind (run row12133Orientation.signs 30 0x5198509851a454a195b8b58151a450a454a1908154b8b58151a454a054b8b198b58191a451a45490b198519850989081a94191a4a941b49891849084))).map Grid.toRows)
private def box12133_9_gram259_run0 : Option (Grid 12) := box12133_9_gram259_run0Rows.map Grid.ofRows
private theorem box12133_9_gram259_run0_eq : (box12133_9_gram258_left.bind (run row12133Orientation.signs 30 0x5198509851a454a195b8b58151a450a454a1908154b8b58151a454a054b8b198b58191a451a45490b198519850989081a94191a4a941b49891849084)) = box12133_9_gram259_run0 := by decide +kernel

private theorem box12133_9_gram259_run : box12133_9_gram258_left.bind (run row12133Orientation.signs 30 0x5198509851a454a195b8b58151a450a454a1908154b8b58151a454a054b8b198b58191a451a45490b198519850989081a94191a4a941b49891849084) = box12133_9_gram259_run0 :=
  box12133_9_gram259_run0_eq

private def box12133_9_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram259_run0 0 0 1 10 (184461637789600) false).map Grid.toRows)
private def box12133_9_gram259_left : Option (Grid 12) := box12133_9_gram259_leftRows.map Grid.ofRows
private theorem box12133_9_gram259_left_eq : splitChild? row12133Orientation.signs box12133_9_gram259_run0 0 0 1 10 (184461637789600) false = box12133_9_gram259_left := by decide +kernel

private def box12133_9_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram259_run0 0 0 1 10 (184461637789600) true).map Grid.toRows)
private def box12133_9_gram259_right : Option (Grid 12) := box12133_9_gram259_rightRows.map Grid.ofRows
private theorem box12133_9_gram259_right_eq : splitChild? row12133Orientation.signs box12133_9_gram259_run0 0 0 1 10 (184461637789600) true = box12133_9_gram259_right := by decide +kernel

private def box12133_9_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram259_left.bind (run row12133Orientation.signs 5 0x509890a550a4a051a941))).map Grid.toRows)
private def box12133_9_gram260_run0 : Option (Grid 12) := box12133_9_gram260_run0Rows.map Grid.ofRows
private theorem box12133_9_gram260_run0_eq : (box12133_9_gram259_left.bind (run row12133Orientation.signs 5 0x509890a550a4a051a941)) = box12133_9_gram260_run0 := by decide +kernel

private theorem box12133_9_gram260_run : box12133_9_gram259_left.bind (run row12133Orientation.signs 5 0x509890a550a4a051a941) = box12133_9_gram260_run0 :=
  box12133_9_gram260_run0_eq

def box12133_9_gram260 : Tree 12 := .close 5 0x509890a550a4a051a941
private theorem box12133_9_gram260_checked : box12133_9_gram260.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram259_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram260_run (by decide +kernel)

private def box12133_9_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram259_right.bind (run row12133Orientation.signs 1 0xa031))).map Grid.toRows)
private def box12133_9_gram261_run0 : Option (Grid 12) := box12133_9_gram261_run0Rows.map Grid.ofRows
private theorem box12133_9_gram261_run0_eq : (box12133_9_gram259_right.bind (run row12133Orientation.signs 1 0xa031)) = box12133_9_gram261_run0 := by decide +kernel

private theorem box12133_9_gram261_run : box12133_9_gram259_right.bind (run row12133Orientation.signs 1 0xa031) = box12133_9_gram261_run0 :=
  box12133_9_gram261_run0_eq

def box12133_9_gram261 : Tree 12 := .close 1 0xa031
private theorem box12133_9_gram261_checked : box12133_9_gram261.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram259_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram261_run (by decide +kernel)

def box12133_9_gram259 : Tree 12 := .split 30 0x5198509851a454a195b8b58151a450a454a1908154b8b58151a454a054b8b198b58191a451a45490b198519850989081a94191a4a941b49891849084 1 10 (184461637789600) box12133_9_gram260 box12133_9_gram261
private theorem box12133_9_gram259_checked : box12133_9_gram259.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram258_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram259_run box12133_9_gram259_left_eq box12133_9_gram259_right_eq box12133_9_gram260_checked box12133_9_gram261_checked

private def box12133_9_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram258_right.bind (run row12133Orientation.signs 20 0x108551a45490908550a454b8b58151a454b8b58151a454b8b580b184b084b498b198509890844081))).map Grid.toRows)
private def box12133_9_gram262_run0 : Option (Grid 12) := box12133_9_gram262_run0Rows.map Grid.ofRows
private theorem box12133_9_gram262_run0_eq : (box12133_9_gram258_right.bind (run row12133Orientation.signs 20 0x108551a45490908550a454b8b58151a454b8b58151a454b8b580b184b084b498b198509890844081)) = box12133_9_gram262_run0 := by decide +kernel

private theorem box12133_9_gram262_run : box12133_9_gram258_right.bind (run row12133Orientation.signs 20 0x108551a45490908550a454b8b58151a454b8b58151a454b8b580b184b084b498b198509890844081) = box12133_9_gram262_run0 :=
  box12133_9_gram262_run0_eq

def box12133_9_gram262 : Tree 12 := .close 20 0x108551a45490908550a454b8b58151a454b8b58151a454b8b580b184b084b498b198509890844081
private theorem box12133_9_gram262_checked : box12133_9_gram262.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram258_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram262_run (by decide +kernel)

def box12133_9_gram258 : Tree 12 := .split 4 0x904191a440818031 4 8 (61625195447456) box12133_9_gram259 box12133_9_gram262
private theorem box12133_9_gram258_checked : box12133_9_gram258.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram254_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram258_run box12133_9_gram258_left_eq box12133_9_gram258_right_eq box12133_9_gram259_checked box12133_9_gram262_checked

def box12133_9_gram254 : Tree 12 := .split 2 0xa041a031 1 8 (72551732516032) box12133_9_gram255 box12133_9_gram258
private theorem box12133_9_gram254_checked : box12133_9_gram254.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram224_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram254_run box12133_9_gram254_left_eq box12133_9_gram254_right_eq box12133_9_gram255_checked box12133_9_gram258_checked

def box12133_9_gram224 : Tree 12 := .split 0 0x0 1 10 (161441033371359) box12133_9_gram225 box12133_9_gram254
theorem box12133_9_gram224_checked : box12133_9_gram224.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram223_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram224_run box12133_9_gram224_left_eq box12133_9_gram224_right_eq box12133_9_gram225_checked box12133_9_gram254_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
