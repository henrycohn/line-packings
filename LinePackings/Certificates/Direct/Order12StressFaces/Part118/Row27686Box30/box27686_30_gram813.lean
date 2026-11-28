module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram797_right.bind (run row27686Orientation.signs 8 0x6320605252735031327075a153717031))).map Grid.toRows)
private def box27686_30_gram813_run0 : Option (Grid 12) := box27686_30_gram813_run0Rows.map Grid.ofRows
private theorem box27686_30_gram813_run0_eq : (box27686_30_gram797_right.bind (run row27686Orientation.signs 8 0x6320605252735031327075a153717031)) = box27686_30_gram813_run0 := by decide +kernel

private theorem box27686_30_gram813_run : box27686_30_gram797_right.bind (run row27686Orientation.signs 8 0x6320605252735031327075a153717031) = box27686_30_gram813_run0 :=
  box27686_30_gram813_run0_eq

private def box27686_30_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram813_run0 0 0 1 10 (130499680364681) false).map Grid.toRows)
private def box27686_30_gram813_left : Option (Grid 12) := box27686_30_gram813_leftRows.map Grid.ofRows
private theorem box27686_30_gram813_left_eq : splitChild? row27686Orientation.signs box27686_30_gram813_run0 0 0 1 10 (130499680364681) false = box27686_30_gram813_left := by decide +kernel

private def box27686_30_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram813_run0 0 0 1 10 (130499680364681) true).map Grid.toRows)
private def box27686_30_gram813_right : Option (Grid 12) := box27686_30_gram813_rightRows.map Grid.ofRows
private theorem box27686_30_gram813_right_eq : splitChild? row27686Orientation.signs box27686_30_gram813_run0 0 0 1 10 (130499680364681) true = box27686_30_gram813_right := by decide +kernel

private def box27686_30_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram813_left.bind (run row27686Orientation.signs 6 0x84a787a387a175a1a471a371))).map Grid.toRows)
private def box27686_30_gram814_run0 : Option (Grid 12) := box27686_30_gram814_run0Rows.map Grid.ofRows
private theorem box27686_30_gram814_run0_eq : (box27686_30_gram813_left.bind (run row27686Orientation.signs 6 0x84a787a387a175a1a471a371)) = box27686_30_gram814_run0 := by decide +kernel

private theorem box27686_30_gram814_run : box27686_30_gram813_left.bind (run row27686Orientation.signs 6 0x84a787a387a175a1a471a371) = box27686_30_gram814_run0 :=
  box27686_30_gram814_run0_eq

private def box27686_30_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram814_run0 0 0 3 7 (-7520441791939) false).map Grid.toRows)
private def box27686_30_gram814_left : Option (Grid 12) := box27686_30_gram814_leftRows.map Grid.ofRows
private theorem box27686_30_gram814_left_eq : splitChild? row27686Orientation.signs box27686_30_gram814_run0 0 0 3 7 (-7520441791939) false = box27686_30_gram814_left := by decide +kernel

private def box27686_30_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram814_run0 0 0 3 7 (-7520441791939) true).map Grid.toRows)
private def box27686_30_gram814_right : Option (Grid 12) := box27686_30_gram814_rightRows.map Grid.ofRows
private theorem box27686_30_gram814_right_eq : splitChild? row27686Orientation.signs box27686_30_gram814_run0 0 0 3 7 (-7520441791939) true = box27686_30_gram814_right := by decide +kernel

private def box27686_30_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram814_left.bind (run row27686Orientation.signs 21 0x527321736352321061a552732173a65376536352321052732173327087a375a39143a371537143717031))).map Grid.toRows)
private def box27686_30_gram815_run0 : Option (Grid 12) := box27686_30_gram815_run0Rows.map Grid.ofRows
private theorem box27686_30_gram815_run0_eq : (box27686_30_gram814_left.bind (run row27686Orientation.signs 21 0x527321736352321061a552732173a65376536352321052732173327087a375a39143a371537143717031)) = box27686_30_gram815_run0 := by decide +kernel

private theorem box27686_30_gram815_run : box27686_30_gram814_left.bind (run row27686Orientation.signs 21 0x527321736352321061a552732173a65376536352321052732173327087a375a39143a371537143717031) = box27686_30_gram815_run0 :=
  box27686_30_gram815_run0_eq

private def box27686_30_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram815_run0 0 0 1 7 (-80399494131144) false).map Grid.toRows)
private def box27686_30_gram815_left : Option (Grid 12) := box27686_30_gram815_leftRows.map Grid.ofRows
private theorem box27686_30_gram815_left_eq : splitChild? row27686Orientation.signs box27686_30_gram815_run0 0 0 1 7 (-80399494131144) false = box27686_30_gram815_left := by decide +kernel

private def box27686_30_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram815_run0 0 0 1 7 (-80399494131144) true).map Grid.toRows)
private def box27686_30_gram815_right : Option (Grid 12) := box27686_30_gram815_rightRows.map Grid.ofRows
private theorem box27686_30_gram815_right_eq : splitChild? row27686Orientation.signs box27686_30_gram815_run0 0 0 1 7 (-80399494131144) true = box27686_30_gram815_right := by decide +kernel

private def box27686_30_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram815_left.bind (run row27686Orientation.signs 32 0x21655273217361828261321086b996b861a596a382a3a9839873a27381732173a6536352637153719731862182703270a940981061a5a67587a375a380a38273527381732173a0738073a65391436352763275a19671a471a37153714371973170313210))).map Grid.toRows)
private def box27686_30_gram816_run0 : Option (Grid 12) := box27686_30_gram816_run0Rows.map Grid.ofRows
private theorem box27686_30_gram816_run0_eq : (box27686_30_gram815_left.bind (run row27686Orientation.signs 32 0x21655273217361828261321086b996b861a596a382a3a9839873a27381732173a6536352637153719731862182703270a940981061a5a67587a375a380a38273527381732173a0738073a65391436352763275a19671a471a37153714371973170313210)) = box27686_30_gram816_run0 := by decide +kernel

private def box27686_30_gram816_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram816_run0.bind (run row27686Orientation.signs 18 0x21655273217361828261321086b996b861a596a382a3a9839873a27381732173a6536352))).map Grid.toRows)
private def box27686_30_gram816_run32 : Option (Grid 12) := box27686_30_gram816_run32Rows.map Grid.ofRows
private theorem box27686_30_gram816_run32_eq : (box27686_30_gram816_run0.bind (run row27686Orientation.signs 18 0x21655273217361828261321086b996b861a596a382a3a9839873a27381732173a6536352)) = box27686_30_gram816_run32 := by decide +kernel

private theorem box27686_30_gram816_run : box27686_30_gram815_left.bind (run row27686Orientation.signs 50 0x21655273217361828261321086b996b861a596a382a3a9839873a27381732173a6536352637153719731862182703270a940981061a5a67587a375a380a38273527381732173a0738073a65391436352763275a19671a471a37153714371973170313210) = box27686_30_gram816_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x21655273217361828261321086b996b861a596a382a3a9839873a27381732173a6536352637153719731862182703270a940981061a5a67587a375a380a38273527381732173a0738073a65391436352763275a19671a471a37153714371973170313210 box27686_30_gram816_run0_eq (box27686_30_gram816_run32_eq)

def box27686_30_gram816 : Tree 12 := .close 50 0x21655273217361828261321086b996b861a596a382a3a9839873a27381732173a6536352637153719731862182703270a940981061a5a67587a375a380a38273527381732173a0738073a65391436352763275a19671a471a37153714371973170313210
private theorem box27686_30_gram816_checked : box27686_30_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram815_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram816_run (by decide +kernel)

private def box27686_30_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram815_right.bind (run row27686Orientation.signs 32 0x98b696839873635286219740321086b961a596a382a390a3a9839873a2738273527381732173a65363715371973140313270a9409810a67587a375a380a3a07391436352763287a175a19671a37153714371973170313210))).map Grid.toRows)
private def box27686_30_gram817_run0 : Option (Grid 12) := box27686_30_gram817_run0Rows.map Grid.ofRows
private theorem box27686_30_gram817_run0_eq : (box27686_30_gram815_right.bind (run row27686Orientation.signs 32 0x98b696839873635286219740321086b961a596a382a390a3a9839873a2738273527381732173a65363715371973140313270a9409810a67587a375a380a3a07391436352763287a175a19671a37153714371973170313210)) = box27686_30_gram817_run0 := by decide +kernel

private def box27686_30_gram817_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram817_run0.bind (run row27686Orientation.signs 12 0x98b696839873635286219740321086b961a596a382a390a3))).map Grid.toRows)
private def box27686_30_gram817_run32 : Option (Grid 12) := box27686_30_gram817_run32Rows.map Grid.ofRows
private theorem box27686_30_gram817_run32_eq : (box27686_30_gram817_run0.bind (run row27686Orientation.signs 12 0x98b696839873635286219740321086b961a596a382a390a3)) = box27686_30_gram817_run32 := by decide +kernel

private theorem box27686_30_gram817_run : box27686_30_gram815_right.bind (run row27686Orientation.signs 44 0x98b696839873635286219740321086b961a596a382a390a3a9839873a2738273527381732173a65363715371973140313270a9409810a67587a375a380a3a07391436352763287a175a19671a37153714371973170313210) = box27686_30_gram817_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b696839873635286219740321086b961a596a382a390a3a9839873a2738273527381732173a65363715371973140313270a9409810a67587a375a380a3a07391436352763287a175a19671a37153714371973170313210 box27686_30_gram817_run0_eq (box27686_30_gram817_run32_eq)

def box27686_30_gram817 : Tree 12 := .close 44 0x98b696839873635286219740321086b961a596a382a390a3a9839873a2738273527381732173a65363715371973140313270a9409810a67587a375a380a3a07391436352763287a175a19671a37153714371973170313210
private theorem box27686_30_gram817_checked : box27686_30_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram815_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram817_run (by decide +kernel)

def box27686_30_gram815 : Tree 12 := .split 21 0x527321736352321061a552732173a65376536352321052732173327087a375a39143a371537143717031 1 7 (-80399494131144) box27686_30_gram816 box27686_30_gram817
private theorem box27686_30_gram815_checked : box27686_30_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram814_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram815_run box27686_30_gram815_left_eq box27686_30_gram815_right_eq box27686_30_gram816_checked box27686_30_gram817_checked

private def box27686_30_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram814_right.bind (run row27686Orientation.signs 32 0x61a5a67552732173a653765363527632321052732173635232105273217332102173984032102173807387a1847132108173217387a1321090a38493a9832173a9409840321090a3a9838173217380738471537140313270a94087a375a3a0739143a37143717031))).map Grid.toRows)
private def box27686_30_gram818_run0 : Option (Grid 12) := box27686_30_gram818_run0Rows.map Grid.ofRows
private theorem box27686_30_gram818_run0_eq : (box27686_30_gram814_right.bind (run row27686Orientation.signs 32 0x61a5a67552732173a653765363527632321052732173635232105273217332102173984032102173807387a1847132108173217387a1321090a38493a9832173a9409840321090a3a9838173217380738471537140313270a94087a375a3a0739143a37143717031)) = box27686_30_gram818_run0 := by decide +kernel

private def box27686_30_gram818_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram818_run0.bind (run row27686Orientation.signs 20 0x61a5a67552732173a653765363527632321052732173635232105273217332102173984032102173))).map Grid.toRows)
private def box27686_30_gram818_run32 : Option (Grid 12) := box27686_30_gram818_run32Rows.map Grid.ofRows
private theorem box27686_30_gram818_run32_eq : (box27686_30_gram818_run0.bind (run row27686Orientation.signs 20 0x61a5a67552732173a653765363527632321052732173635232105273217332102173984032102173)) = box27686_30_gram818_run32 := by decide +kernel

private theorem box27686_30_gram818_run : box27686_30_gram814_right.bind (run row27686Orientation.signs 52 0x61a5a67552732173a653765363527632321052732173635232105273217332102173984032102173807387a1847132108173217387a1321090a38493a9832173a9409840321090a3a9838173217380738471537140313270a94087a375a3a0739143a37143717031) = box27686_30_gram818_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x61a5a67552732173a653765363527632321052732173635232105273217332102173984032102173807387a1847132108173217387a1321090a38493a9832173a9409840321090a3a9838173217380738471537140313270a94087a375a3a0739143a37143717031 box27686_30_gram818_run0_eq (box27686_30_gram818_run32_eq)

private def box27686_30_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram818_run32 0 0 1 7 (-80399494131144) false).map Grid.toRows)
private def box27686_30_gram818_left : Option (Grid 12) := box27686_30_gram818_leftRows.map Grid.ofRows
private theorem box27686_30_gram818_left_eq : splitChild? row27686Orientation.signs box27686_30_gram818_run32 0 0 1 7 (-80399494131144) false = box27686_30_gram818_left := by decide +kernel

private def box27686_30_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram818_run32 0 0 1 7 (-80399494131144) true).map Grid.toRows)
private def box27686_30_gram818_right : Option (Grid 12) := box27686_30_gram818_rightRows.map Grid.ofRows
private theorem box27686_30_gram818_right_eq : splitChild? row27686Orientation.signs box27686_30_gram818_run32 0 0 1 7 (-80399494131144) true = box27686_30_gram818_right := by decide +kernel

private def box27686_30_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram818_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a67598a396a39873a6536352763286213270a940974086b9a67587a396a382a3a983a273827352732173a07375a19671a471a371637197317031))).map Grid.toRows)
private def box27686_30_gram819_run0 : Option (Grid 12) := box27686_30_gram819_run0Rows.map Grid.ofRows
private theorem box27686_30_gram819_run0_eq : (box27686_30_gram818_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a67598a396a39873a6536352763286213270a940974086b9a67587a396a382a3a983a273827352732173a07375a19671a471a371637197317031)) = box27686_30_gram819_run0 := by decide +kernel

private theorem box27686_30_gram819_run : box27686_30_gram818_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a67598a396a39873a6536352763286213270a940974086b9a67587a396a382a3a983a273827352732173a07375a19671a471a371637197317031) = box27686_30_gram819_run0 :=
  box27686_30_gram819_run0_eq

def box27686_30_gram819 : Tree 12 := .close 32 0x63a996b898b6a67598a396a39873a6536352763286213270a940974086b9a67587a396a382a3a983a273827352732173a07375a19671a471a371637197317031
private theorem box27686_30_gram819_checked : box27686_30_gram819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram818_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram819_run (by decide +kernel)

private def box27686_30_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram818_right.bind (run row27686Orientation.signs 32 0x6190618086b960a996b898b661a5a67596a398738073a65363526052763263715371804197315031403186213270a94086b961a5a67587a396a375a382a390a38493a983a2738273527381732173a073a65391436352763287a175a19671a471a371637153714371973170313210))).map Grid.toRows)
private def box27686_30_gram820_run0 : Option (Grid 12) := box27686_30_gram820_run0Rows.map Grid.ofRows
private theorem box27686_30_gram820_run0_eq : (box27686_30_gram818_right.bind (run row27686Orientation.signs 32 0x6190618086b960a996b898b661a5a67596a398738073a65363526052763263715371804197315031403186213270a94086b961a5a67587a396a375a382a390a38493a983a2738273527381732173a073a65391436352763287a175a19671a471a371637153714371973170313210)) = box27686_30_gram820_run0 := by decide +kernel

private def box27686_30_gram820_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram820_run0.bind (run row27686Orientation.signs 23 0x6190618086b960a996b898b661a5a67596a398738073a65363526052763263715371804197315031403186213270))).map Grid.toRows)
private def box27686_30_gram820_run32 : Option (Grid 12) := box27686_30_gram820_run32Rows.map Grid.ofRows
private theorem box27686_30_gram820_run32_eq : (box27686_30_gram820_run0.bind (run row27686Orientation.signs 23 0x6190618086b960a996b898b661a5a67596a398738073a65363526052763263715371804197315031403186213270)) = box27686_30_gram820_run32 := by decide +kernel

private theorem box27686_30_gram820_run : box27686_30_gram818_right.bind (run row27686Orientation.signs 55 0x6190618086b960a996b898b661a5a67596a398738073a65363526052763263715371804197315031403186213270a94086b961a5a67587a396a375a382a390a38493a983a2738273527381732173a073a65391436352763287a175a19671a471a371637153714371973170313210) = box27686_30_gram820_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x6190618086b960a996b898b661a5a67596a398738073a65363526052763263715371804197315031403186213270a94086b961a5a67587a396a375a382a390a38493a983a2738273527381732173a073a65391436352763287a175a19671a471a371637153714371973170313210 box27686_30_gram820_run0_eq (box27686_30_gram820_run32_eq)

def box27686_30_gram820 : Tree 12 := .close 55 0x6190618086b960a996b898b661a5a67596a398738073a65363526052763263715371804197315031403186213270a94086b961a5a67587a396a375a382a390a38493a983a2738273527381732173a073a65391436352763287a175a19671a471a371637153714371973170313210
private theorem box27686_30_gram820_checked : box27686_30_gram820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram818_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram820_run (by decide +kernel)

def box27686_30_gram818 : Tree 12 := .split 52 0x61a5a67552732173a653765363527632321052732173635232105273217332102173984032102173807387a1847132108173217387a1321090a38493a9832173a9409840321090a3a9838173217380738471537140313270a94087a375a3a0739143a37143717031 1 7 (-80399494131144) box27686_30_gram819 box27686_30_gram820
private theorem box27686_30_gram818_checked : box27686_30_gram818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram814_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram818_run box27686_30_gram818_left_eq box27686_30_gram818_right_eq box27686_30_gram819_checked box27686_30_gram820_checked

def box27686_30_gram814 : Tree 12 := .split 6 0x84a787a387a175a1a471a371 3 7 (-7520441791939) box27686_30_gram815 box27686_30_gram818
private theorem box27686_30_gram814_checked : box27686_30_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram813_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram814_run box27686_30_gram814_left_eq box27686_30_gram814_right_eq box27686_30_gram815_checked box27686_30_gram818_checked

private def box27686_30_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram813_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_30_gram821_run0 : Option (Grid 12) := box27686_30_gram821_run0Rows.map Grid.ofRows
private theorem box27686_30_gram821_run0_eq : (box27686_30_gram813_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_30_gram821_run0 := by decide +kernel

private theorem box27686_30_gram821_run : box27686_30_gram813_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_30_gram821_run0 :=
  box27686_30_gram821_run0_eq

private def box27686_30_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram821_run0 0 0 3 7 (-7520441791939) false).map Grid.toRows)
private def box27686_30_gram821_left : Option (Grid 12) := box27686_30_gram821_leftRows.map Grid.ofRows
private theorem box27686_30_gram821_left_eq : splitChild? row27686Orientation.signs box27686_30_gram821_run0 0 0 3 7 (-7520441791939) false = box27686_30_gram821_left := by decide +kernel

private def box27686_30_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram821_run0 0 0 3 7 (-7520441791939) true).map Grid.toRows)
private def box27686_30_gram821_right : Option (Grid 12) := box27686_30_gram821_rightRows.map Grid.ofRows
private theorem box27686_30_gram821_right_eq : splitChild? row27686Orientation.signs box27686_30_gram821_run0 0 0 3 7 (-7520441791939) true = box27686_30_gram821_right := by decide +kernel

private def box27686_30_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram821_left.bind (run row27686Orientation.signs 22 0x961061a5a653635260525273817387a15371503140313270a94087a375a38493a0739143a371537143717031))).map Grid.toRows)
private def box27686_30_gram822_run0 : Option (Grid 12) := box27686_30_gram822_run0Rows.map Grid.ofRows
private theorem box27686_30_gram822_run0_eq : (box27686_30_gram821_left.bind (run row27686Orientation.signs 22 0x961061a5a653635260525273817387a15371503140313270a94087a375a38493a0739143a371537143717031)) = box27686_30_gram822_run0 := by decide +kernel

private theorem box27686_30_gram822_run : box27686_30_gram821_left.bind (run row27686Orientation.signs 22 0x961061a5a653635260525273817387a15371503140313270a94087a375a38493a0739143a371537143717031) = box27686_30_gram822_run0 :=
  box27686_30_gram822_run0_eq

private def box27686_30_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram822_run0 0 0 1 7 (-80399494131144) false).map Grid.toRows)
private def box27686_30_gram822_left : Option (Grid 12) := box27686_30_gram822_leftRows.map Grid.ofRows
private theorem box27686_30_gram822_left_eq : splitChild? row27686Orientation.signs box27686_30_gram822_run0 0 0 1 7 (-80399494131144) false = box27686_30_gram822_left := by decide +kernel

private def box27686_30_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram822_run0 0 0 1 7 (-80399494131144) true).map Grid.toRows)
private def box27686_30_gram822_right : Option (Grid 12) := box27686_30_gram822_rightRows.map Grid.ofRows
private theorem box27686_30_gram822_right_eq : splitChild? row27686Orientation.signs box27686_30_gram822_run0 0 0 1 7 (-80399494131144) true = box27686_30_gram822_right := by decide +kernel

private def box27686_30_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram822_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a675987396736352763286217621a9409740321086b961a596a390a398738273527381732173a6537653635287a163715371973140313270a94098409610a67587a375a390a352738173a07380739143763275a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_30_gram823_run0 : Option (Grid 12) := box27686_30_gram823_run0Rows.map Grid.ofRows
private theorem box27686_30_gram823_run0_eq : (box27686_30_gram822_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a675987396736352763286217621a9409740321086b961a596a390a398738273527381732173a6537653635287a163715371973140313270a94098409610a67587a375a390a352738173a07380739143763275a1a4718471a371537143717031)) = box27686_30_gram823_run0 := by decide +kernel

private def box27686_30_gram823_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram823_run0.bind (run row27686Orientation.signs 19 0x63a996b898b6a675987396736352763286217621a9409740321086b961a596a390a398738273))).map Grid.toRows)
private def box27686_30_gram823_run32 : Option (Grid 12) := box27686_30_gram823_run32Rows.map Grid.ofRows
private theorem box27686_30_gram823_run32_eq : (box27686_30_gram823_run0.bind (run row27686Orientation.signs 19 0x63a996b898b6a675987396736352763286217621a9409740321086b961a596a390a398738273)) = box27686_30_gram823_run32 := by decide +kernel

private theorem box27686_30_gram823_run : box27686_30_gram822_left.bind (run row27686Orientation.signs 51 0x63a996b898b6a675987396736352763286217621a9409740321086b961a596a390a398738273527381732173a6537653635287a163715371973140313270a94098409610a67587a375a390a352738173a07380739143763275a1a4718471a371537143717031) = box27686_30_gram823_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63a996b898b6a675987396736352763286217621a9409740321086b961a596a390a398738273527381732173a6537653635287a163715371973140313270a94098409610a67587a375a390a352738173a07380739143763275a1a4718471a371537143717031 box27686_30_gram823_run0_eq (box27686_30_gram823_run32_eq)

def box27686_30_gram823 : Tree 12 := .close 51 0x63a996b898b6a675987396736352763286217621a9409740321086b961a596a390a398738273527381732173a6537653635287a163715371973140313270a94098409610a67587a375a390a352738173a07380739143763275a1a4718471a371537143717031
private theorem box27686_30_gram823_checked : box27686_30_gram823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram822_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram823_run (by decide +kernel)

private def box27686_30_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram822_right.bind (run row27686Orientation.signs 32 0x5296957475a392a3a2735273a953975395629652321096a392a3a273527321735471637153713270a940a675957475a390a3a07395437632a4715471a3715371437197317031))).map Grid.toRows)
private def box27686_30_gram824_run0 : Option (Grid 12) := box27686_30_gram824_run0Rows.map Grid.ofRows
private theorem box27686_30_gram824_run0_eq : (box27686_30_gram822_right.bind (run row27686Orientation.signs 32 0x5296957475a392a3a2735273a953975395629652321096a392a3a273527321735471637153713270a940a675957475a390a3a07395437632a4715471a3715371437197317031)) = box27686_30_gram824_run0 := by decide +kernel

private def box27686_30_gram824_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram824_run0.bind (run row27686Orientation.signs 3 0x5296957475a3))).map Grid.toRows)
private def box27686_30_gram824_run32 : Option (Grid 12) := box27686_30_gram824_run32Rows.map Grid.ofRows
private theorem box27686_30_gram824_run32_eq : (box27686_30_gram824_run0.bind (run row27686Orientation.signs 3 0x5296957475a3)) = box27686_30_gram824_run32 := by decide +kernel

private theorem box27686_30_gram824_run : box27686_30_gram822_right.bind (run row27686Orientation.signs 35 0x5296957475a392a3a2735273a953975395629652321096a392a3a273527321735471637153713270a940a675957475a390a3a07395437632a4715471a3715371437197317031) = box27686_30_gram824_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x5296957475a392a3a2735273a953975395629652321096a392a3a273527321735471637153713270a940a675957475a390a3a07395437632a4715471a3715371437197317031 box27686_30_gram824_run0_eq (box27686_30_gram824_run32_eq)

def box27686_30_gram824 : Tree 12 := .close 35 0x5296957475a392a3a2735273a953975395629652321096a392a3a273527321735471637153713270a940a675957475a390a3a07395437632a4715471a3715371437197317031
private theorem box27686_30_gram824_checked : box27686_30_gram824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram822_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram824_run (by decide +kernel)

def box27686_30_gram822 : Tree 12 := .split 22 0x961061a5a653635260525273817387a15371503140313270a94087a375a38493a0739143a371537143717031 1 7 (-80399494131144) box27686_30_gram823 box27686_30_gram824
private theorem box27686_30_gram822_checked : box27686_30_gram822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram821_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram822_run box27686_30_gram822_left_eq box27686_30_gram822_right_eq box27686_30_gram823_checked box27686_30_gram824_checked

private def box27686_30_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram821_right.bind (run row27686Orientation.signs 32 0x61a5a6537653635284935273984091403210849321739840321090a3849381732173807387a184716371a9409840321090a384938173217380738471a94087a190a340313270a94087a3a0739143a37143717031))).map Grid.toRows)
private def box27686_30_gram825_run0 : Option (Grid 12) := box27686_30_gram825_run0Rows.map Grid.ofRows
private theorem box27686_30_gram825_run0_eq : (box27686_30_gram821_right.bind (run row27686Orientation.signs 32 0x61a5a6537653635284935273984091403210849321739840321090a3849381732173807387a184716371a9409840321090a384938173217380738471a94087a190a340313270a94087a3a0739143a37143717031)) = box27686_30_gram825_run0 := by decide +kernel

private def box27686_30_gram825_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram825_run0.bind (run row27686Orientation.signs 10 0x61a5a65376536352849352739840914032108493))).map Grid.toRows)
private def box27686_30_gram825_run32 : Option (Grid 12) := box27686_30_gram825_run32Rows.map Grid.ofRows
private theorem box27686_30_gram825_run32_eq : (box27686_30_gram825_run0.bind (run row27686Orientation.signs 10 0x61a5a65376536352849352739840914032108493)) = box27686_30_gram825_run32 := by decide +kernel

private theorem box27686_30_gram825_run : box27686_30_gram821_right.bind (run row27686Orientation.signs 42 0x61a5a6537653635284935273984091403210849321739840321090a3849381732173807387a184716371a9409840321090a384938173217380738471a94087a190a340313270a94087a3a0739143a37143717031) = box27686_30_gram825_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x61a5a6537653635284935273984091403210849321739840321090a3849381732173807387a184716371a9409840321090a384938173217380738471a94087a190a340313270a94087a3a0739143a37143717031 box27686_30_gram825_run0_eq (box27686_30_gram825_run32_eq)

private def box27686_30_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram825_run32 0 0 1 7 (-80399494131144) false).map Grid.toRows)
private def box27686_30_gram825_left : Option (Grid 12) := box27686_30_gram825_leftRows.map Grid.ofRows
private theorem box27686_30_gram825_left_eq : splitChild? row27686Orientation.signs box27686_30_gram825_run32 0 0 1 7 (-80399494131144) false = box27686_30_gram825_left := by decide +kernel

private def box27686_30_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram825_run32 0 0 1 7 (-80399494131144) true).map Grid.toRows)
private def box27686_30_gram825_right : Option (Grid 12) := box27686_30_gram825_rightRows.map Grid.ofRows
private theorem box27686_30_gram825_right_eq : splitChild? row27686Orientation.signs box27686_30_gram825_run32 0 0 1 7 (-80399494131144) true = box27686_30_gram825_right := by decide +kernel

private def box27686_30_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram825_left.bind (run row27686Orientation.signs 32 0x63a996b898b6987396736352a62186217621a940974086b961a596a390a39873a2738273527381732173a073a653635276329671637153719741973140313270a9409840a67587a375a352739143763275a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_30_gram826_run0 : Option (Grid 12) := box27686_30_gram826_run0Rows.map Grid.ofRows
private theorem box27686_30_gram826_run0_eq : (box27686_30_gram825_left.bind (run row27686Orientation.signs 32 0x63a996b898b6987396736352a62186217621a940974086b961a596a390a39873a2738273527381732173a073a653635276329671637153719741973140313270a9409840a67587a375a352739143763275a1a4718471a371537143717031)) = box27686_30_gram826_run0 := by decide +kernel

private def box27686_30_gram826_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram826_run0.bind (run row27686Orientation.signs 15 0x63a996b898b6987396736352a62186217621a940974086b961a596a390a3))).map Grid.toRows)
private def box27686_30_gram826_run32 : Option (Grid 12) := box27686_30_gram826_run32Rows.map Grid.ofRows
private theorem box27686_30_gram826_run32_eq : (box27686_30_gram826_run0.bind (run row27686Orientation.signs 15 0x63a996b898b6987396736352a62186217621a940974086b961a596a390a3)) = box27686_30_gram826_run32 := by decide +kernel

private theorem box27686_30_gram826_run : box27686_30_gram825_left.bind (run row27686Orientation.signs 47 0x63a996b898b6987396736352a62186217621a940974086b961a596a390a39873a2738273527381732173a073a653635276329671637153719741973140313270a9409840a67587a375a352739143763275a1a4718471a371537143717031) = box27686_30_gram826_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x63a996b898b6987396736352a62186217621a940974086b961a596a390a39873a2738273527381732173a073a653635276329671637153719741973140313270a9409840a67587a375a352739143763275a1a4718471a371537143717031 box27686_30_gram826_run0_eq (box27686_30_gram826_run32_eq)

def box27686_30_gram826 : Tree 12 := .close 47 0x63a996b898b6987396736352a62186217621a940974086b961a596a390a39873a2738273527381732173a073a653635276329671637153719741973140313270a9409840a67587a375a352739143763275a1a4718471a371537143717031
private theorem box27686_30_gram826_checked : box27686_30_gram826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram825_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram826_run (by decide +kernel)

private def box27686_30_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram825_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a67575a398739652635276328621a9409740954086b961a596a392a390a39873a27382735273817321735073a65363525471637153719741973140313270a9409840a67587a375a390a35273a0739143763275a19671a4718471a3715371437197317031))).map Grid.toRows)
private def box27686_30_gram827_run0 : Option (Grid 12) := box27686_30_gram827_run0Rows.map Grid.ofRows
private theorem box27686_30_gram827_run0_eq : (box27686_30_gram825_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a67575a398739652635276328621a9409740954086b961a596a392a390a39873a27382735273817321735073a65363525471637153719741973140313270a9409840a67587a375a390a35273a0739143763275a19671a4718471a3715371437197317031)) = box27686_30_gram827_run0 := by decide +kernel

private def box27686_30_gram827_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram827_run0.bind (run row27686Orientation.signs 21 0x63a996b898b6a67575a398739652635276328621a9409740954086b961a596a392a390a39873a2738273))).map Grid.toRows)
private def box27686_30_gram827_run32 : Option (Grid 12) := box27686_30_gram827_run32Rows.map Grid.ofRows
private theorem box27686_30_gram827_run32_eq : (box27686_30_gram827_run0.bind (run row27686Orientation.signs 21 0x63a996b898b6a67575a398739652635276328621a9409740954086b961a596a392a390a39873a2738273)) = box27686_30_gram827_run32 := by decide +kernel

private theorem box27686_30_gram827_run : box27686_30_gram825_right.bind (run row27686Orientation.signs 53 0x63a996b898b6a67575a398739652635276328621a9409740954086b961a596a392a390a39873a27382735273817321735073a65363525471637153719741973140313270a9409840a67587a375a390a35273a0739143763275a19671a4718471a3715371437197317031) = box27686_30_gram827_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63a996b898b6a67575a398739652635276328621a9409740954086b961a596a392a390a39873a27382735273817321735073a65363525471637153719741973140313270a9409840a67587a375a390a35273a0739143763275a19671a4718471a3715371437197317031 box27686_30_gram827_run0_eq (box27686_30_gram827_run32_eq)

def box27686_30_gram827 : Tree 12 := .close 53 0x63a996b898b6a67575a398739652635276328621a9409740954086b961a596a392a390a39873a27382735273817321735073a65363525471637153719741973140313270a9409840a67587a375a390a35273a0739143763275a19671a4718471a3715371437197317031
private theorem box27686_30_gram827_checked : box27686_30_gram827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram825_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram827_run (by decide +kernel)

def box27686_30_gram825 : Tree 12 := .split 42 0x61a5a6537653635284935273984091403210849321739840321090a3849381732173807387a184716371a9409840321090a384938173217380738471a94087a190a340313270a94087a3a0739143a37143717031 1 7 (-80399494131144) box27686_30_gram826 box27686_30_gram827
private theorem box27686_30_gram825_checked : box27686_30_gram825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram821_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram825_run box27686_30_gram825_left_eq box27686_30_gram825_right_eq box27686_30_gram826_checked box27686_30_gram827_checked

def box27686_30_gram821 : Tree 12 := .split 2 0x75a1a471 3 7 (-7520441791939) box27686_30_gram822 box27686_30_gram825
private theorem box27686_30_gram821_checked : box27686_30_gram821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram813_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram821_run box27686_30_gram821_left_eq box27686_30_gram821_right_eq box27686_30_gram822_checked box27686_30_gram825_checked

def box27686_30_gram813 : Tree 12 := .split 8 0x6320605252735031327075a153717031 1 10 (130499680364681) box27686_30_gram814 box27686_30_gram821
theorem box27686_30_gram813_checked : box27686_30_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram797_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram813_run box27686_30_gram813_left_eq box27686_30_gram813_right_eq box27686_30_gram814_checked box27686_30_gram821_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
